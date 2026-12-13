import Rank104
/- Two exceptional pair classes and the loss of the forbidden actual pairs.
All energies include diagonal pairs. -/
namespace UnitCircleNetwork.Cutting
open T4
variable {X Y Z : Type} {m n u v C A h : Nat}

theorem twoTail {P : X → Y → Prop} {Bad Dense : X → X → Prop}
    (_hn : 0<n) (cap : (h^2)^v*n ≤ A^v*n^v)
    (small : AtMost (incidences Bad) (m*h*n^3))
    (rare : AtMost (incidences Dense) (m*h*n^2))
    (light : ∀ x x', x≠x' → ¬Bad x x' → AtMost (fun y => P x y ∧ P x' y) m)
    (medium : ∀ x x', x≠x' → Bad x x' → ¬Dense x x' →
      AtMost (fun y => P x y ∧ P x' y) (m*h))
    (large : ∀ x x', x≠x' → Bad x x' → Dense x x' →
      AtMost (fun y => P x y ∧ P x' y) (m*n)) :
    ∃ b, Tail P Bad m b ∧ b^v*n ≤ (2*m^2*A)^v*(n^4)^v := by
  let R := fun (x : X × X) y => x.1≠x.2 ∧ Bad x.1 x.2 ∧ P x.1 y ∧ P x.2 y
  have i : AtMost (fun z : (X × X) × Y =>
      incidences Bad z.1 ∧ R z.1 z.2 ∧ ¬Dense z.1.1 z.1.2) (m*h*n^3*(m*h)) := by
    apply rows (Q:=fun x y => R x y ∧ ¬Dense x.1 x.2) small
    intro x bx
    by_cases e : x.1≠x.2 ∧ ¬Dense x.1 x.2
    · exact (medium _ _ e.1 bx e.2).weaken fun _ w => w.1.2.2
    · exact emptyBound fun _ w => e ⟨w.1.1,w.2⟩
  have j : AtMost (fun z : (X × X) × Y =>
      incidences Dense z.1 ∧ R z.1 z.2) (m*h*n^2*(m*n)) := by
    apply rows (Q:=R) rare
    intro x dx
    by_cases e : x.1≠x.2 ∧ Bad x.1 x.2
    · exact (large _ _ e.1 e.2 dx).weaken fun _ w => w.2.2
    · exact emptyBound fun _ w => e ⟨w.1,w.2.1⟩
  have s : m*h*n^3*(m*h)+m*h*n^2*(m*n) ≤ 2*m^2*h^2*n^3 := by
    have a : m*h*n^3*(m*h) = m^2*h^2*n^3 := by rw [Nat.pow_two,Nat.pow_two]; ac_rfl
    have b : m*h*n^2*(m*n) = m^2*h*n^3 := by rw [Nat.pow_two m,Nat.pow_succ n 2];ac_rfl
    have u := Nat.mul_le_mul_right (n^3) (Nat.mul_le_mul_left (m^2) (Nat.le_pow (a:=h) (by decide : 0<2)))
    rw [a,b,show 2*m^2*h^2*n^3=2*(m^2*h^2*n^3) by ac_rfl]
    omega
  refine ⟨2*m^2*h^2*n^3,⟨light,?_⟩,?_⟩
  · refine AtMost.pull (fun w : X × X × Y => ((w.1,w.2.1),w.2.2))
      (fun _ _ e => congrArg (fun z => (z.1.1,z.1.2,z.2)) e) ?_ ((i.union j).increase s)
    rintro ⟨x,x',y⟩ w
    by_cases d : Dense x x'
    · exact .inr ⟨d,w⟩
    · exact .inl ⟨w.2.1,w,d⟩
  · calc
      _ = ((2*m^2)*n^3)^v*((h^2)^v*n) := by
        rw [←Nat.mul_assoc,←Nat.mul_pow]; congr 2; ac_rfl
      _ ≤ ((2*m^2)*n^3)^v*(A^v*n^v) := Nat.mul_le_mul_left _ cap
      _ = _ := by rw [←Nat.mul_pow,←Nat.mul_pow,←Nat.mul_pow,Nat.pow_succ n 3]; congr 1; ac_rfl

end UnitCircleNetwork.Cutting
namespace UnitCircleNetwork.Cutting
open T4
variable {X Y Z : Type} {m n u v C A h : Nat}

theorem weakenPower {L R : Nat} (hn : 0<n) (pu : 0<u) (e : u≤v)
    (a : L^u*n ≤ R^u) : L^v*n ≤ R^v := by
  have g : L ≤ R := (Nat.pow_le_pow_iff_left (Nat.ne_of_gt pu)).mp
    (Nat.le_trans (Nat.le_mul_of_pos_right _ hn) a)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_right_comm]
  exact Nat.mul_le_mul a (Nat.pow_le_pow_left g _)

theorem addPower {L R A B : Nat} (a : L^u*n ≤ (A*m)^u) (b : R^u*n ≤ (B*m)^u) :
    (L+R)^u*n ≤ (2*(A+B))^u*m^u := by
  have x : max L R ^ u * n ≤ ((A+B)*m)^u := by
    rcases Nat.le_total L R with l|l
    · rw [Nat.max_eq_right l]
      exact Nat.le_trans b (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right m (Nat.le_add_left B A)) u)
    · rw [Nat.max_eq_left l]
      exact Nat.le_trans a (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right m (Nat.le_add_right A B)) u)
  apply Nat.le_trans (Nat.mul_le_mul_right n (Nat.pow_le_pow_left
    (show L+R ≤ 2*max L R by omega) u))
  rw [Nat.mul_pow,Nat.mul_assoc,←Nat.mul_pow,Nat.mul_assoc,Nat.mul_pow 2]
  exact Nat.mul_le_mul_left _ x

theorem sumBill {l W : Nat} (hn : 0<n) (pu : 0<u) (pv : 0<v)
    (cap : (h^2)^v*n ≤ A^v*n^v) (bill : W^u*n ≤ C^u*(n^3)^u)
    (t : l^2 ≤ n*W) :
    (l+2*n*h)^(2*max u v)*n ≤ (2*(C+2*A))^(2*max u v)*(n^2)^(2*max u v) := by
  have a : l^(2*u)*n ≤ (C*n^2)^(2*u) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    apply Nat.le_trans (Nat.mul_le_mul_right n (Nat.pow_le_pow_left t u))
    rw [Nat.mul_pow,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ bill)
    rw [←Nat.mul_pow,←Nat.mul_pow]
    apply Nat.pow_le_pow_left
    rw [Nat.mul_pow C,←Nat.pow_mul,Nat.mul_left_comm,Nat.pow_succ n 3,Nat.mul_comm n (n^3)]
    exact Nat.mul_le_mul_right _ (Nat.le_pow (by decide))
  have b : (2*n*h)^(2*v)*n ≤ (2*A*n^2)^(2*v) := by
    calc
      _ = (2*n)^(2*v)*((h^2)^v*n) := by rw [Nat.mul_pow,Nat.pow_mul h,Nat.mul_assoc]
      _ ≤ (2*n)^(2*v)*(A^v*n^v) := Nat.mul_le_mul_left _ cap
      _ ≤ (2*n)^(2*v)*(A*n)^(2*v) := by
        rw [←Nat.mul_pow,Nat.mul_comm 2 v,Nat.pow_mul (A*n)]
        exact Nat.mul_le_mul_left _ (Nat.le_pow (by decide))
      _ = _ := by rw [←Nat.mul_pow,Nat.pow_two n];congr 1;ac_rfl
  exact addPower (weakenPower hn (by omega) (Nat.mul_le_mul_left 2 (Nat.le_max_left u v)) a)
    (weakenPower hn (by omega) (Nat.mul_le_mul_left 2 (Nat.le_max_right u v)) b)

end UnitCircleNetwork.Cutting
namespace UnitCircleNetwork.Cutting
open T4
variable {X Y Z : Type} {m n u v C A h : Nat}
  {H : X → Y → Z → Prop} {P : (X × X) → (Y × Y) → Prop} {E : Y → Z → Prop}

theorem table (hz : Labels Z n) (lat : Latin H)
    (hn : 0<n) (pu : 0<u) (pv : 0<v) (cap : (h^2)^v*n ≤ A^v*n^v)
    (loss : AtMost (incidences E) (2*n*h))
    (hit : ∀ x x' y y' z, H x y z → H x' y' z → ¬E y z → ¬E y' z → P (x,x') (y,y'))
    (good : GoodCount P n u C) :
    ∃ L, AtMost (entries H) L ∧
      L^(2*max u v)*n ≤ (2*(C+2*A))^(2*max u v)*(n^2)^(2*max u v) := by
  obtain ⟨W,w,b⟩ := good
  let G := fun x y z => H x y z ∧ ¬E y z
  have lat' := latin_sub (G:=G) lat fun _ _ _ a => a.1
  have common' : AtMost (incidences (common G)) W := by
    refine w.weaken ?_
    rintro ⟨⟨x,x'⟩,y,y'⟩ ⟨z,⟨a,e⟩,a',e'⟩
    exact hit x x' y y' z a a' e e'
  have count : AtMost (entries G) W := by
    obtain ⟨f,t⟩ := common'
    refine ⟨fun z => f ⟨((z.val.1,z.val.1),(z.val.2.1,z.val.2.1)),
      z.val.2.2,z.property,z.property⟩,?_⟩
    rintro ⟨⟨x,y,z⟩,g⟩ ⟨⟨x',y',z'⟩,g'⟩ hh
    have a : ((x,x),(y,y))=((x',x'),(y',y')) := congrArg Subtype.val (t hh)
    obtain rfl : x=x' := congrArg (fun u => u.1.1) a
    obtain rfl : y=y' := congrArg (fun u => u.2.1) a
    exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (lat'.z g g')))
  obtain ⟨l,c,L,nd,a,rfl⟩ := qty count
  have s := latinSquare hz lat' common' L nd a
  have p : AtMost (fun v => entries H v ∧ E v.2.1 v.2.2) (2*n*h) := by
    obtain ⟨f,t⟩ := loss
    refine ⟨fun z => f ⟨z.val.2,z.property.2⟩,?_⟩
    rintro ⟨⟨x,y,z⟩,g,_⟩ ⟨⟨x',y',z'⟩,g',_⟩ hh
    have e : (y,z)=(y',z') := congrArg Subtype.val (t hh)
    obtain rfl : y=y' := congrArg Prod.fst e
    obtain rfl : z=z' := congrArg Prod.snd e
    exact Subtype.ext (Prod.ext (lat.x g g') rfl)
  refine ⟨_,(c.union p).weaken ?_,sumBill hn pu pv cap b s⟩
  intro z g
  by_cases t : E z.2.1 z.2.2
  · exact .inr ⟨g,t⟩
  · exact .inl ⟨g,t⟩

end UnitCircleNetwork.Cutting

namespace UnitCircleNetwork.Cutting
open T4

theorem labelSquare {X : Type} {n : Nat} (xs : Labels X n) :
    AtMost (fun _ : X × X => True) (n^2) := by
  rw [Nat.pow_two]
  exact AtMost.byCode (fun t => pair (xs.f t.1) (xs.f t.2))
    (fun _ _ _ _ e => Prod.ext (xs.inj (pair_inj e).1) (xs.inj (pair_inj e).2))

theorem Control.transfer {I J : Type} {P : I × J → Prop} (w : Control P)
    (m A v : Nat) (pv : 0<v) :
    ∃ s B : Nat, 0<s ∧
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {n h : Nat}
        (p : X × X → I) (q : Y × Y → J) (E : Y → Z → Prop)
        (Bad Dense : (X × X) → (X × X) → Prop),
      Labels X n → Labels Y n → Labels Z n → Latin H → 0<n →
      (h^2)^v*n ≤ A^v*n^v → AtMost (incidences E) (2*n*h) →
      (∀ x x' y y' z, H x y z → H x' y' z → ¬E y z → ¬E y' z →
        P (p (x,x'),q (y,y'))) →
      AtMost (incidences Bad) (m*h*n^3) → AtMost (incidences Dense) (m*h*n^2) →
      (∀ x x', x≠x' → ¬Bad x x' → AtMost (fun y => P (p x,q y) ∧ P (p x',q y)) m) →
      (∀ x x', x≠x' → Bad x x' → ¬Dense x x' →
        AtMost (fun y => P (p x,q y) ∧ P (p x',q y)) (m*h)) →
      (∀ x x', x≠x' → Bad x x' → Dense x x' →
        AtMost (fun y => P (p x,q y) ∧ P (p x',q y)) (m*n)) →
      ∃ L, AtMost (entries H) L ∧ L^s*n ≤ B^s*(n^2)^s := by
  obtain ⟨u,C,pu,g⟩ := w.gain m (2*m^2*A) pv
  refine ⟨2*max u v,2*(C+2*A),by omega,?_⟩
  intro X Y Z H n h p q E Bad Dense hx hy hz lat hn cap loss hit small rare light medium large
  obtain ⟨b,t,r⟩ := twoTail (P:=fun x y => P (p x,q y)) hn cap small rare light medium large
  exact table hz lat hn pu pv cap loss hit (g p q Bad hn (labelSquare hx) (labelSquare hy) t r)

end UnitCircleNetwork.Cutting

#check UnitCircleNetwork.Cutting.twoTail
#print axioms UnitCircleNetwork.Cutting.twoTail
#check UnitCircleNetwork.Cutting.weakenPower
#print axioms UnitCircleNetwork.Cutting.weakenPower
#check UnitCircleNetwork.Cutting.addPower
#print axioms UnitCircleNetwork.Cutting.addPower
#check UnitCircleNetwork.Cutting.sumBill
#print axioms UnitCircleNetwork.Cutting.sumBill
#check UnitCircleNetwork.Cutting.table
#print axioms UnitCircleNetwork.Cutting.table
#check UnitCircleNetwork.Cutting.labelSquare
#print axioms UnitCircleNetwork.Cutting.labelSquare
#check UnitCircleNetwork.Cutting.Control.transfer
#print axioms UnitCircleNetwork.Cutting.Control.transfer
