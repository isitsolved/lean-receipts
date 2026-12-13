import Rank104
/- Independence of the coefficient fields in the rich-curve lemma.
Each branch may have been obtained in a separate ground. -/
namespace UnitCircleNetwork.T4.QE
open Lean.Grind Chords Chords.Jets Chords.T3Fiber Chords.T3Fiber.Curve E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : E104Plane.Coeff F} {d m : Nat}

def tiny (l : List F) := Scalars.acl l.get

theorem tinyOver (l : List F) : Over (tiny l) l := by
  intro z e
  obtain ⟨i,rfl⟩ := List.get_of_mem e
  exact Scalars.input l.get i

theorem tinyInside [IsCharP F 0] {l : List F} (kc : RelClosed k)
    (w : Over k l) {a : F} (t : (tiny l).mem a) : k.mem a := by
  apply kc k.zero
  apply Classical.byContradiction
  intro h
  obtain ⟨D,u,s⟩ := Extension.variation charOfGround (Chart.baseRing k) _ h
  have e := t D (fun i => u (w _ (l.get_mem i)))
  grind

theorem restrictGeneric {h n : Nat} {R : Raw F h n} {x y : F}
    (t : R.Source k x y) (i : ∀ {a}, K.mem a → k.mem a)
    (u : Over K R.top) (l : ∀ r, r∈R.low → Over K r) :
    R.Source K x y := by
  refine ⟨u,l,fun _ w => t.tr _ (overOf w i),?_,t.point,t.active⟩
  intro L hL s e
  apply t.degree L hL _ e
  intro a g
  obtain ⟨p,q,n,r⟩ := s _ g
  exact ⟨raisePoly i p,raisePoly i q,by rwa [raiseEv],by rwa [raiseEv,raiseEv]⟩

theorem Subcurve.shrink [IsCharP F 0] (z : Subcurve k d) (kc : RelClosed k) :
    ∃ l : List F, z.R.Source (tiny l) z.X z.Y := by
  let L := z.R.top ++ z.R.low.flatten
  have w : Over k L := by
    intro a u
    rcases List.mem_append.mp u with t|t
    · exact z.src.top _ t
    obtain ⟨l,h,b⟩ := List.mem_flatten.mp t
    exact z.src.low l h _ b
  obtain ⟨a,b⟩ := Cut.splitList (tinyOver L)
  exact ⟨L,restrictGeneric z.src (tinyInside kc w) a
    (fun l u x m => b _ (List.mem_flatten.mpr ⟨l,u,m⟩))⟩

theorem Subcurve.preserveSource [IsCharP F 0] (z : Subcurve k d)
    (cl : Closed F) (kc : RelClosed k) (i : ∀ {t}, k.mem t → K.mem t)
    (bc : RelClosed K) (room : Room K) :
    ∃ x y, z.R.Source K x y := by
  obtain ⟨x,_,f,_⟩ := room.pair charOfGround
  have tr : Trans K x := transIff.mpr f
  have tr0 : Trans k x := fun l h => tr l (overOf h i)
  obtain ⟨_,f⟩ := Raw.fromSource cl z.h (d+1)
  obtain ⟨Z,M,_,t,l⟩ := f z.R k z.X z.Y z.src
  obtain ⟨y,hy⟩ := M.rootAt cl (t.symm ▸ z.src.active) tr0
  rw [Curve.on,M.leadEq,M.lowEq,t,l] at hy
  exact ⟨x,y,z.promote (p:=(x,y)) cl kc i bc room tr hy⟩

def shared (P Q : Pt F → F) (x : F) := ∃ y, P (x,y)=0 ∧ Q (x,y)=0

theorem Subcurve.vanish [IsCharP F 0] (z : Subcurve k d) (cl : Closed F)
    (big : Large F) (kc : RelClosed k) {Q : Pt F → F} (q : Plane m Q)
    (a : T4.unlimited (shared z.eqn.f Q)) :
    ∀ p : Pt F, z.eqn.f p=0 → Q p=0 := by
  obtain ⟨l,t⟩ := z.shrink kc
  obtain ⟨s,w⟩ := Cut.writtenPlane q
  let A : Subcurve (tiny l) d := ⟨z.h,z.le,z.R,z.X,z.Y,t,z.vertical,z.plane⟩
  let K := tiny (l++s)
  have r : Room K := reserveRoom (Scalars.reserve big (Exhaust.fin _) _)
  have bc : RelClosed K := Scalars.rel _
  obtain ⟨u,v⟩ := Cut.splitList (tinyOver (l++s))
  obtain ⟨x,y,f⟩ := A.preserveSource cl (Scalars.rel _) (tinyInside bc u) bc r
  let B : Subcurve K d := ⟨z.h,z.le,z.R,x,y,f,z.vertical,z.plane⟩
  obtain ⟨P,j⟩ := mixedPoly B.R.top B.R.low B.src.top B.src.low
  have key : ∀ b c, P.ev b c=B.R.f b c := fun b c => (j b c).1
  obtain ⟨Q',e⟩ := w K v
  have U : T4.unlimited (fun b => ∃ c, P.ev b c=0 ∧ Q'.ev b c=0) := by
    intro n h
    apply a n
    apply h.weaken
    rintro b ⟨c,i,m⟩
    exact ⟨c, by rw [key]; exact i, by rw [e]; exact m⟩
  have i := Cut.commonPoint cl big.infinite bc B key U
  obtain ⟨k,T,n,o⟩ := Cut.polynomialAt cl big.infinite bc B key i
  rintro ⟨b,c⟩ h
  have m : B.R.f b c=0 := h
  have y := o b c
  rw [key,e,m] at y
  grind

end UnitCircleNetwork.T4.QE
/- Uniform overlap for distinct ambient supports, and rich rows after
grouping by their actual traces. -/
namespace UnitCircleNetwork.T4.QE
open Lean.Grind Chords Chords.T3Fiber Chords.T3Fiber.Curve E104Plane
variable {F : Type} [Field F] {k K : E104Plane.Coeff F} {d m : Nat}

theorem sharedBudget (cl : Closed F) (inf : Unbounded F) (d m : Nat) :
    ∃ h, ∀ (P : Equation F d) (Q : Equation F m),
      ¬T4.unlimited (shared P.f Q.f) → AtMost (shared P.f Q.f) h := by
  let D := Equation F d × Equation F m
  let A := allCoeff D F
  let B := A.more.more
  let i := fun u : (D × F) × F => u.1.1
  have co : ∀ f : D → F, B.mem (fun a => f (i a)) :=
    fun f => Algebra.pull (Algebra.pull (show A.mem f from True.intro))
  have pt : Point B (fun a => (a.1.2,a.2)) := ⟨Algebra.pull A.last,A.more.last⟩
  have p := Formula.zero (planeMem inf (fun P : D => P.1.deg) co pt)
  have q := Formula.zero (planeMem inf (fun P : D => P.2.deg) co pt)
  have f : Formula A.more (fun a => shared a.1.1.f a.1.2.f a.2) :=
    eliminate cl inf (p.both q)
  obtain ⟨h,w⟩ := f.dichotomy
  exact ⟨h,fun P Q g => (w (P,Q)).resolve_right fun t =>
    g ((cofinite_iff inf (w (P,Q))).mp ⟨h,t⟩)⟩

theorem oneWay [IsCharP F 0] (cl : Closed F) (big : Large F)
    {p : Subcurve k d} {q : Subcurve K m} (kc : RelClosed k) (bc : RelClosed K)
    (a : T4.unlimited (shared p.eqn.f q.eqn.f)) :
    ∀ z, p.eqn.f z=0 ↔ q.eqn.f z=0 := by
  have b : T4.unlimited (shared q.eqn.f p.eqn.f) := by
    intro n t
    apply a n
    refine t.weaken ?_
    rintro x ⟨y,h,g⟩
    exact ⟨y,g,h⟩
  exact fun z => ⟨p.vanish cl big kc q.plane a z,q.vanish cl big bc p.plane b z⟩

theorem pairBudget [IsCharP F 0] (cl : Closed F) (big : Large F) (d m : Nat) :
    ∃ h, ∀ {k K : E104Plane.Coeff F} (p : Subcurve k d) (q : Subcurve K m),
      RelClosed k → RelClosed K → ¬(∀ z, p.eqn.f z=0 ↔ q.eqn.f z=0) →
      AtMost (fun z => p.eqn.f z=0 ∧ q.eqn.f z=0) h := by
  obtain ⟨h,w⟩ := sharedBudget cl big.infinite (2*d+1) (2*m+1)
  refine ⟨h*(2*d+1),?_⟩
  intro k K p q kc bc u
  have r := w p.eqn q.eqn (fun s => u (oneWay cl big kc bc s))
  have l := T4.rows (Q:=fun x y => p.eqn.f (x,y)=0) r
    (fun x _ => (p.eqn.deg.vertical x).roots (p.vertical x))
  exact l.weaken fun z e => ⟨⟨z.2,e⟩,e.1⟩

end UnitCircleNetwork.T4.QE

namespace UnitCircleNetwork.Cutting
open Lean.Grind Chords Chords.T3Fiber Chords.T3Fiber.Curve E104Plane T4 T4.QE
variable {F : Type} [Field F] {S : RealSlice F}

theorem richSources [IsCharP F 0] (D : Grid.Split S) (big : Large F)
    (d q : Nat) : ∃ E C : Nat, 0<E ∧
      ∀ {I J : Type} {k : I → E104Plane.Coeff F} (p : ∀ i, Subcurve (k i) d)
        (z : J → Pt F) {m n : Nat},
      0<n → AtMost (fun _ : I => True) m → AtMost (fun _ : J => True) n →
      (∀ i, RelClosed (k i)) → Function.Injective z →
      (∀ i i', (∀ j, (p i).eqn.f (z j)=0 ↔ (p i').eqn.f (z j)=0) → i=i') →
      SparseCost (fun i j => (p i).eqn.f (z j)=0) n m q E C := by
  obtain ⟨e,h⟩ := pairBudget D.closed big d d
  obtain ⟨E,C,pos,w⟩ := richPlane D big.infinite (2*d+1) e q
  refine ⟨E,C,pos,?_⟩
  intro I J k p z m n hn R N kc inj diff
  refine w (fun i => (p i).eqn.f) z hn R N (fun i => (p i).plane) ?_
  intro i i' l
  exact AtMost.pull z inj (fun _ e => e) (h _ _ (kc i) (kc i')
    (fun g => l (diff i i' (fun j => g (z j)))))

end UnitCircleNetwork.Cutting

namespace UnitCircleNetwork.Occ

open Cutting T4 Chords T4.QE

variable {X Y Z : Type} {n h u M e A B t d : Nat} {H : X → Y → Z → Prop}

def used (H : X → Y → Z → Prop) (x : X) := ∃ y z, H x y z

def MinX (H : X → Y → Z → Prop) (h : Nat) :=
  ∀ x y z, H x y z → T4.heavy H h 1 x

def block (H : X → Y → Z → Prop) (P : Y → Prop) (Q : Z → Prop) (x : X) (v : Y × Z) :=
  H x v.1 v.2 ∧ P v.1 ∧ Q v.2

def Box (H : X → Y → Z → Prop) (P : Y → Prop) (Q : Z → Prop) (M u : Nat) :=
  ∀ (l : List X), l.Nodup → l.length ≤ M →
    ∀ (v : List (X × Y × Z)), v.Nodup →
      (∀ w, w ∈ v → w.1 ∈ l ∧ block H P Q w.1 w.2) → v.length < (u+1)^2

def rich (T : (Z → Prop) → Prop) (A : Nat) (Q : Z → Prop) :=
  T Q ∧ ¬AtMost Q (2*A)

def Wealth (T : (Z → Prop) → Prop) (n A B : Nat) :=
  AtMost (fun t : (Z → Prop) × Z => rich T A t.1 ∧ t.1 t.2) (2*(n*B))

def Spread (H : X → Y → Z → Prop) (P : Y → Prop)
    (T : (Z → Prop) → Prop) (e : Nat) :=
  ∀ x, ∃ K : (Z → Prop) → Prop, AtMost K e ∧ (∀ Q, K Q → T Q) ∧
    AtMost (fun z => (∃ y, H x y z ∧ P y) ∧ ∀ Q, K Q → ¬Q z) e

theorem sized {P : X → Prop} (l : List X) (sub : ∀ x, P x → x ∈ l) :
    AtMost P l.length := by
  classical
  have m (x : {x // P x}) := List.mem_iff_get.mp (sub x.val x.property)
  exact ⟨fun x => (m x).choose,fun x y e => Subtype.ext
    ((m x).choose_spec.symm.trans ((congrArg l.get e).trans (m y).choose_spec))⟩

theorem from_labels (l : Labels X n) (P : X → Prop) : AtMost P n :=
  AtMost.byCode l.f (fun _ _ _ _ e => l.inj e)

theorem block_cap (lat : Latin H) {x : X} {P : Y → Prop} {Q : Z → Prop}
    (q : AtMost Q M) : AtMost (block H P Q x) M := by
  obtain ⟨g,i⟩ := q
  refine ⟨fun u => g ⟨u.val.2,u.property.2.2⟩,?_⟩
  rintro ⟨⟨y,z⟩,a⟩ ⟨⟨y',z'⟩,b⟩ e
  have ez : z=z' := congrArg Subtype.val (i e)
  subst z'
  exact Subtype.ext (Prod.ext (lat.y a.1 b.1) rfl)

theorem occupied_rows (lat : Latin H) {P : Y → Prop} {Q : Z → Prop}
    (cap : AtMost Q M) (T : Box H P Q M u) :
    AtMost (fun x => ¬AtMost (block H P Q x) u) u := by
  apply AtMost.of_list
  intro l nd hm
  by_cases a : l.length ≤ u
  · exact a
  have um : u < M := by
    have pos : 0 < l.length := by omega
    obtain ⟨x,m⟩ := List.exists_mem_of_length_pos pos
    exact Nat.lt_of_not_ge (fun e => hm x m ((block_cap lat cap).increase e))
  let k := l.take (u+1)
  have d : k.Nodup := (List.take_sublist _ _).nodup nd
  have sz : k.length=u+1 := by simp [k,Nat.min_eq_left (show u+1≤l.length by omega)]
  obtain ⟨v,r,h,b⟩ := Cutting.packets (P:=block H P Q) (n:=u) d
    (fun x m => hm _ (List.take_subset _ _ m))
  have c := T k d (by omega) v r h
  rw [sz] at b
  rw [Nat.pow_two] at c
  omega

theorem transfer (lat : Latin H) (xs : Labels X n)
    {P : Y → Prop} {T : (Z → Prop) → Prop}
    (spread : Spread H P T e) (money : Wealth T n A B)
    (cap : ∀ Q, T Q → AtMost Q M) (pair : ∀ Q, T Q → Box H P Q M u) :
    AtMost (fun w : X × Y × Z => H w.1 w.2.1 w.2.2 ∧ P w.2.1)
      (n*(e+e*(2*A+u)) + (2*(n*B))*u) := by
  classical
  let Light := fun x v => ∀ Q, rich T A Q → Q v → AtMost (block H P Q x) u
  let L := fun x (t : Y × Z) => H x t.1 t.2 ∧ P t.1 ∧ Light x t.2
  have each (x : X) : AtMost (L x) (e+e*(2*A+u)) := by
    obtain ⟨K,count,ok,out⟩ := spread x
    let Q' := fun z => (∃ y, H x y z ∧ P y) ∧ ∀ Q, K Q → ¬Q z
    have a : AtMost (block H P Q' x) e := block_cap lat out
    let W := fun Q t => block H P Q x t ∧ Light x t.2
    have c : ∀ Q, K Q → AtMost (W Q) (2*A+u) := by
      intro Q b
      by_cases z : AtMost Q (2*A)
      · exact ((block_cap (P:=P) (x:=x) lat z).increase (Nat.le_add_right _ _)).weaken
          (fun _ w => w.1)
      by_cases l : AtMost (block H P Q x) u
      · exact (l.increase (Nat.le_add_left _ _)).weaken (fun _ w => w.1)
      exact ⟨fun w => False.elim (l (w.property.2 Q ⟨ok _ b,z⟩ w.property.1.2.2)),
        fun w _ _ => False.elim (l (w.property.2 Q ⟨ok _ b,z⟩ w.property.1.2.2))⟩
    refine (a.union (count.proj (Q:=W) c)).weaken ?_
    rintro t ⟨i,j,l⟩
    by_cases b : ∃ Q, K Q ∧ Q t.2
    · obtain ⟨Q,k,z⟩ := b
      exact .inr ⟨Q,k,⟨i,j,z⟩,l⟩
    · exact .inl ⟨i,j,⟨t.1,i,j⟩,fun Q k z => b ⟨Q,k,z⟩⟩
  have lo := T4.rows (Q:=L) (from_labels xs (fun _ => True)) (fun x _ => each x)
  let W := fun (t : (Z → Prop) × Z) (w : X × Y × Z) =>
    (¬AtMost (block H P t.1 w.1) u) ∧ H w.1 w.2.1 w.2.2 ∧ w.2.2=t.2
  have high (t : (Z → Prop) × Z) (q : rich T A t.1 ∧ t.1 t.2) : AtMost (W t) u := by
    obtain ⟨g,inj⟩ := occupied_rows lat (cap _ q.1.1) (pair _ q.1.1)
    refine ⟨fun w => g ⟨w.val.1,w.property.1⟩,?_⟩
    rintro ⟨⟨x,y,z⟩,a⟩ ⟨⟨x',y',z'⟩,b⟩ l
    have ex : x=x' := congrArg Subtype.val (inj l)
    have ez : z=z' := a.2.2.trans b.2.2.symm
    subst x' z'
    exact Subtype.ext (Prod.ext rfl (Prod.ext (lat.y a.2.1 b.2.1) rfl))
  refine (lo.union (AtMost.proj (Q:=W) money high)).weaken ?_
  rintro w ⟨h,p⟩
  by_cases g : Light w.1 w.2.2
  · exact .inl ⟨trivial,h,p,g⟩
  · have ex : ∃ Q, rich T A Q ∧ Q w.2.2 ∧ ¬AtMost (block H P Q w.1) u := by
      apply Classical.byContradiction
      exact fun no => g (fun Q c e => Classical.byContradiction (fun t => no ⟨Q,c,e,t⟩))
    obtain ⟨Q,m,z,t⟩ := ex
    exact .inr ⟨(Q,w.2.2),⟨m,z⟩,t,h,rfl⟩

end UnitCircleNetwork.Occ

namespace UnitCircleNetwork.Occ
open Cutting T4 Chords T4.QE

variable {X Y Z : Type} {M n A B C E q v d : Nat}

theorem largest (P : Nat → Prop) (h : P 0) (M : Nat) :
    ∃ t, P t ∧ t≤M ∧ ∀ i, i≤M → P i → i≤t := by
  induction M with
  | zero => exact ⟨0,h,Nat.le_refl _,fun _ b _ => b⟩
  | succ m ih =>
    by_cases e : P (m+1)
    · exact ⟨_,e,Nat.le_refl _,fun _ b _ => b⟩
    obtain ⟨t,u,p,l⟩ := ih
    exact ⟨t,u,by omega,fun i j x => l i (by
      have ne : i ≠ m+1 := fun k => e (k ▸ x)
      omega) x⟩

theorem whole {P : X → Prop} (h : AtMost P n) :
    AtMost (fun _ : {x // P x} => True) n := by
  obtain ⟨f,i⟩ := h
  exact ⟨fun x => f x.val,fun _ _ e => Subtype.ext (i e)⟩

def Bills (T : (Z → Prop) → Prop) (n A B : Nat) :=
  ∀ (W : (Z → Prop) → Prop) (m : Nat), AtMost W m → (∀ Q, W Q → T Q) →
    AtMost (fun t : (Z → Prop) × Z => W t.1 ∧ t.1 t.2) (m*A+n*B)

theorem wealthy {T : (Z → Prop) → Prop} (h : Bills T n A B) : Wealth T n A B := by
  have small : AtMost (rich T A) (n*B) := by
    apply AtMost.of_list
    intro l hl hm
    obtain ⟨k,d,s,g⟩ := Cutting.packets (P:=fun (Q : Z → Prop) z => Q z)
      (n:=2*A) hl (fun Q e => (hm Q e).2)
    have p := h (fun Q => Q ∈ l) l.length (sized _ (fun _ u => u)) (fun Q z => (hm Q z).1)
    have b := p.list k d s
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc,Nat.mul_one] at g
    omega
  obtain ⟨m,a,⟨l,d,s,e⟩⟩ := qty small
  have bill := h _ m a (fun _ u => u.1)
  obtain ⟨k,nd,j,u⟩ := Cutting.packets (P:=fun (Q : Z → Prop) z => Q z)
    (n:=2*A) d (fun _ b => (s _ b).2)
  have y := bill.list k nd (fun _ z => ⟨s _ (j _ z).1,(j _ z).2⟩)
  rw [e,Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc,Nat.mul_one] at u
  exact bill.increase (by omega)

def Support {F : Type} [Lean.Grind.Field F] (z : Z → Pt F) (d : Nat) (Q : Z → Prop) :=
  ∃ k : E104Plane.Coeff F, Chords.T3Fiber.Curve.RelClosed k ∧
    ∃ p : Subcurve k d, ∀ j, p.eqn.f (z j)=0 ↔ Q j

open Lean.Grind Chords.T3Fiber Chords.T3Fiber.Curve
variable {F : Type} [Field F] {S : RealSlice F}

theorem resources [IsCharP F 0] (D : Grid.Split S) (big : Large F) (d q : Nat) (pq : 0<q) :
    ∃ E C : Nat, 0<E ∧
      ∀ {Z : Type} {n : Nat} (z : Z → Pt F), 0<n → Labels Z n → Function.Injective z →
      ∃ A B, Wealth (Support z d) n A B ∧ (A^2)^E*n ≤ C^E*n^E ∧ B^q ≤ C^q*n := by
  obtain ⟨E,C,pe,H⟩ := richSources D big d q
  refine ⟨E,C,pe,?_⟩
  intro Z n z hn l inj
  obtain ⟨a,g,_,top⟩ := largest (fun a => (a^2)^E*n ≤ C^E*n^E)
    (by rw [show (0:Nat)^2=0 by decide,Nat.zero_pow pe,Nat.zero_mul];omega)
    (C^E*n^E)
  obtain ⟨b,w,_,bot⟩ := largest (fun b => b^q ≤ C^q*n)
    (by rw [Nat.zero_pow pq]; omega) (C^q*n)
  refine ⟨a,b,wealthy ?_,g,w⟩
  intro W m wm v
  let I := {Q // W Q}
  let k := fun i : I => (v i.val i.property).choose
  have h (i : I) := (v i.val i.property).choose_spec
  let p := fun i : I => (h i).2.choose
  have onP (i : I) (j : Z) : (p i).eqn.f (z j)=0 ↔ i.val j := (h i).2.choose_spec j
  have sep : ∀ i i', (∀ j, (p i).eqn.f (z j)=0 ↔ (p i').eqn.f (z j)=0) → i=i' := by
    intro i i' same
    exact Subtype.ext (funext fun j => propext
      (((onP i j).symm.trans (same j)).trans (onP i' j)))
  obtain ⟨A,B,u,s,t⟩ := H (k:=k) p z hn (whole wm) (from_labels l _) (fun i => (h i).1) inj sep
  have small : A ≤ a := top A (by
    exact Nat.le_trans (Nat.le_pow (by decide : 0<2)) (Nat.le_trans (Nat.le_pow pe)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ hn) s))) s
  have large : B ≤ b := bot B (Nat.le_trans (Nat.le_pow pq) t) t
  obtain ⟨f,ff⟩ := u.increase (Nat.add_le_add (Nat.mul_le_mul_left m small) (Nat.mul_le_mul_left n large))
  refine ⟨fun w => f ⟨(⟨w.val.1,w.property.1⟩,w.val.2),(onP _ _).mpr w.property.2⟩,?_⟩
  intro x y e
  have eq := congrArg Subtype.val (ff e)
  exact Subtype.ext (congrArg (fun t : I × Z => (t.1.val,t.2)) eq)

end UnitCircleNetwork.Occ

namespace UnitCircleNetwork.Occ
open Lean.Grind Chords Cutting T4 T4.QE Chords.T3Fiber

variable {F X Y Z : Type} [Field F] {S : RealSlice F} {H : X → Y → Z → Prop}
  {R : Realization F H} {n d e k M C u : Nat}

def Occup (p : X → Pt F) (d M : Nat) := ∀ P, planes p d P → AtMost P M

def Sends (H : X → Y → Z → Prop) (q : Y → Pt F) (r : Z → Pt F) (d e : Nat) :=
  ∀ (x : X) f, Plane d f → (∃ z, f z≠0) → ∃ g, Plane e g ∧ (∃ z, g z≠0) ∧
    ∀ y z, H x y z → f (q y)=0 → g (r z)=0

theorem Support.plane {z : Z → Pt F} {Q : Z → Prop}
    (a : Support z e Q) (le : 2*e+1≤k) : planes z k Q := by
  obtain ⟨_,_,p,v⟩ := a
  exact ⟨p.eqn.f,upPlane p.eqn.deg le,p.eqn.nz,funext fun j => propext (v j).symm⟩

theorem spread [IsCharP F 0] (cl : Closed F) (big : Large F)
    (t : Table R S n) (move : Sends H R.q R.r d e)
    {P : Y → Prop} (a : planes R.q d P) : Spread H P (Support R.r e) e := by
  obtain ⟨f,b,c,rfl⟩ := a
  intro x
  obtain ⟨g,p,z,h⟩ := move x f b c
  obtain ⟨k,r,_,⟨l,m,u⟩,_⟩ := coverTriples cl big p p p z z z
  let K := fun Q : Z → Prop => ∃ s : Subcurve k e, s∈l ∧ ∀ j, s.eqn.f (R.r j)=0 ↔ Q j
  have cap : AtMost K e := by
    let L : List (Z → Prop) := l.map fun s j => s.eqn.f (R.r j)=0
    refine (sized L ?_).increase (by change L.length≤e; simpa [L] using m)
    rintro Q ⟨s,j,t⟩
    exact List.mem_map.mpr ⟨s,j,funext fun i => propext (t i)⟩
  refine ⟨K,cap,fun _ v => ⟨k,r,v.choose,v.choose_spec.2⟩,?_⟩
  refine AtMost.pull (fun j => (R.r j).1) (t.sep.r true) ?_ u
  rintro j ⟨⟨y,i,fz⟩,o⟩
  refine ⟨(R.r j).2,h _ _ i fz,?_⟩
  intro s e eq
  exact o (fun i => s.eqn.f (R.r i)=0) ⟨s,e,fun _ => .rfl⟩ eq

def subH (H : X → Y → Z → Prop) (L : X → Prop) (P : Y → Prop) (Q : Z → Prop)
    (x : {x // L x}) (y : {y // P y}) (z : {z // Q z}) := H x.val y.val z.val

def subR (R : Realization F H) (L : X → Prop) (P : Y → Prop) (Q : Z → Prop) :
    Realization F (subH H L P Q) where
  p x := R.p x.val
  q y := R.q y.val
  r z := R.r z.val
  c x y z := R.c x.val y.val z.val
  tri _ _ _ e := R.tri _ _ _ e
  distinct := by
    intro x y z b c d u v e
    obtain ⟨i,j,k⟩ := R.distinct _ _ _ _ _ _ u v e
    exact ⟨Subtype.ext i,Subtype.ext j,Subtype.ext k⟩

theorem subtable (t : Table R S n)
    {L : X → Prop} {P : Y → Prop} {Q : Z → Prop}
    (l : AtMost L M) (p : AtMost P M) (q : AtMost Q M) (h : 0<M) :
    Table (subR R L P Q) S M := by
  refine ⟨⟨fun a _ _ b => Subtype.ext (t.sep.p a b),
      fun a _ _ b => Subtype.ext (t.sep.q a b),
      fun a _ _ b => Subtype.ext (t.sep.r a b)⟩,
    fun _ => t.first _,fun _ => t.second _,fun _ => t.third _,
    ⟨fun a b => Subtype.ext (t.lat.x a b),fun a b => Subtype.ext (t.lat.y a b),
      fun a b => Subtype.ext (t.lat.z a b)⟩,?_,?_,?_,h⟩
  · exact ⟨⟨l.choose,l.choose_spec⟩⟩
  · exact ⟨⟨p.choose,p.choose_spec⟩⟩
  · exact ⟨⟨q.choose,q.choose_spec⟩⟩

def Top (C M u : Nat) :=
  u ≤ M ∧ (u^2)^512*M ≤ C^512*(M^2)^512 ∧
    ∀ i, i ≤ M → (i^2)^512*M ≤ C^512*(M^2)^512 → i ≤ u

set_option exponentiation.threshold 2048 in
theorem top (C M : Nat) : ∃ u, Top C M u := by
  obtain ⟨u,p,l,w⟩ := largest (fun i => (i^2)^512*M ≤ C^512*(M^2)^512)
    (by rw [show ((0:Nat)^2)^512=0 by decide,Nat.zero_mul];omega) M
  exact ⟨u,l,p,w⟩

set_option exponentiation.threshold 2048 in
theorem localBox (out : Output S k C) (t : Table R S n) (hm : 0<M) (mx : Top C M u)
    {P : Y → Prop} {Q : Z → Prop} (pa : AtMost P M) (qa : AtMost Q M)
    (p : planes R.q k P) (q : planes R.r k Q) : Box H P Q M u := by
  intro l _ le v nd mem
  let L := fun x => x∈l
  let J := subR R L P Q
  have lm : AtMost L M := (sized l (fun _ h => h)).increase le
  obtain ⟨U,b,z,h⟩ := out (subtable t lm pa qa hm)
  obtain ⟨f,a,d,e⟩ := p
  obtain ⟨g,i,j,y⟩ := q
  let u' := fun x => f (J.q x)=0
  let v' := fun x => g (J.r x)=0
  have b' := b (fun w => u' w.2.1 ∧ v' w.2.2) (.qr
    ⟨fun x => f x=0,⟨f,a,d,rfl⟩,rfl⟩ ⟨fun x => g x=0,⟨g,i,j,rfl⟩,rfl⟩)
  let A := fun w : X × Y × Z => L w.1 ∧ block H P Q w.1 w.2
  have cap : AtMost A U := by
    obtain ⟨F,inj⟩ := b'
    have lift (w : {w // A w}) :
        Strata.inside (subH H L P Q) (fun t => u' t.2.1 ∧ v' t.2.2)
          (⟨w.val.1,w.property.1⟩,⟨w.val.2.1,w.property.2.2.1⟩,⟨w.val.2.2,w.property.2.2.2⟩) :=
      ⟨w.property.2.1,show f (R.q w.val.2.1)=0 from Eq.mp (congrFun e _) w.property.2.2.1,
        show g (R.r w.val.2.2)=0 from Eq.mp (congrFun y _) w.property.2.2.2⟩
    refine ⟨fun w => F ⟨_,lift w⟩,?_⟩
    intro x y l
    have eq := congrArg Subtype.val (inj l)
    exact Subtype.ext (congrArg
      (fun t : {x // L x} × {y // P y} × {z // Q z} => (t.1.val,t.2.1.val,t.2.2.val)) eq)
  have m := cap.list v nd mem
  apply Nat.lt_of_not_ge
  intro no
  have r := Nat.le_trans no m
  have s := Strata.unsquare (Nat.le_trans r z)
  have f := mx.2.2 (u+1) s (Nat.le_trans
    (Nat.mul_le_mul_right M (Nat.pow_le_pow_left r 512)) h)
  omega

end UnitCircleNetwork.Occ

namespace UnitCircleNetwork.Occ
open Lean.Grind Chords Cutting T4 T4.QE Chords.T3Fiber
variable {F X Y Z : Type} [Field F] {S : RealSlice F} {H : X → Y → Z → Prop}
  {R : Realization F H} {n d e k M C h u E A B : Nat}

def Dense (H : X → Y → Z → Prop) (h : Nat) := ∀ x, T4.heavy H h 1 x

def Price (n e A B u : Nat) := n*(e+e*(2*A+u)) + (2*(n*B))*u

theorem mass {P : Y → Prop} (g : Dense (rotH H) h)
    (upper : AtMost (fun w : X × Y × Z => H w.1 w.2.1 w.2.2 ∧ P w.2.1) M)
    {l : List Y} (nd : l.Nodup) (adm : ∀ y, y∈l → P y) :
    l.length*h ≤ M := by
  obtain ⟨v,u,i,c⟩ := T4.manyRecords (H:=rotH H) (f:=P) (v:=1) (n:=h)
    nd (fun y a => ⟨adm y a,g y⟩)
  rw [Nat.mul_one] at c
  let f := fun w : Y × Z × X => (w.2.2,w.1,w.2.1)
  have inj : Function.Injective f :=
    fun a b e => congrArg (fun t : X × Y × Z => (t.2.1,t.2.2,t.1)) e
  have b := upper.list (v.map f) (Counting.nodupMap u f inj) (by
    intro t ht
    obtain ⟨w,a,rfl⟩ := List.mem_map.mp ht
    exact ⟨(i _ a).2.2,(i _ a).2.1⟩)
  rw [List.length_map] at b
  exact Nat.le_trans c b

set_option exponentiation.threshold 2048 in
theorem moveCost [IsCharP F 0] (cl : Closed F) (big : Large F)
    (t : Table R S n) (hi : Dense (rotH H) h) (move : Sends H R.q R.r d e)
    (dk : d≤k) (ek : 2*e+1≤k)
    (cash : Wealth (Support R.r e) n A B)
    (out : Output S k C) (pos : 0<M) (mx : Top C M u)
    (qy : Occup R.q k M) (rz : Occup R.r k M)
    {P : Y → Prop} (support : planes R.q d P)
    {l : List Y} (nd : l.Nodup) (adm : ∀ y, y∈l → P y) :
    l.length*h ≤ Price n e A B u := by
  have pl : planes R.q k P := by
    obtain ⟨f,a,b,rfl⟩ := support
    exact ⟨f,upPlane a dk,b,rfl⟩
  have cap : ∀ Q, Support R.r e Q → AtMost Q M := fun Q g => rz Q (g.plane ek)
  obtain ⟨x⟩ := t.xs
  have a := transfer t.lat x (spread cl big t move support) cash cap (fun Q g =>
    localBox out t pos mx (qy P pl) (cap Q g) pl (g.plane ek))
  exact mass hi a nd adm

def swapR (R : Realization F H) : Realization F (swapH H) where
  p := R.p
  q := R.r
  r := R.q
  c := fun x z y => R.c x y z
  tri := by
    intro x z y h
    obtain ⟨u,v,w,a,b,c⟩ := R.tri _ _ _ h
    exact ⟨u,w,v,c,Ne.symm b,a⟩
  distinct := by
    intro x z y u w v a b c
    obtain ⟨j,k,l⟩ := R.distinct _ _ _ _ _ _ a b c
    exact ⟨j,l,k⟩

theorem swapTable (t : Table R S n) : Table (swapR R) S n :=
  ⟨⟨t.sep.p,t.sep.r,t.sep.q⟩,t.first,t.third,t.second,t.lat.swap,t.xs,t.zs,t.ys,t.pos⟩

theorem Dense.swap (g : Dense H h) : Dense (swapH H) h := by
  intro x
  obtain ⟨l,a,b,c⟩ := g x
  refine ⟨l.map Prod.swap,Counting.nodupMap a _ (fun _ _ e => congrArg Prod.swap e),?_,?_⟩
  · intro w m
    obtain ⟨i,j,rfl⟩ := List.mem_map.mp m
    exact b i j
  · rwa [List.length_map]

end UnitCircleNetwork.Occ

namespace UnitCircleNetwork.Occ

variable {C E K n p t u h e M A B W r : Nat}

set_option exponentiation.threshold 16384

theorem unpack (x y a : Nat) (pa : 0<a) (b : x^a ≤ y^a) : x ≤ y := by
  by_cases h : x ≤ y
  · exact h
  exact False.elim (Nat.not_lt_of_ge b (Nat.pow_lt_pow_left (Nat.lt_of_not_ge h) (Nat.ne_of_gt pa)))

theorem price_bound (ht : t*h ≤ Price n e A B u) (hn : 0<n) (hp : n ≤ h*p) :
    t ≤ (4*e+2)*p*(A+1) ∨ t ≤ (4*e+2)*p*(B+1)*u := by
  have aux {v : Nat} (av : A+1≤v) (bv : (B+1)*u≤v) : t ≤ (4*e+2)*p*v := by
    have va : 1+2*A+u ≤ 4*v := by rw [Nat.succ_mul] at bv; omega
    have vb : 2*B*u ≤ 2*v := by
      rw [Nat.succ_mul] at bv
      rw [Nat.mul_assoc]
      omega
    have z : Price n e A B u ≤ n*((4*e+2)*v) := by
      calc
        _ = n*(e*(1+2*A+u)+2*B*u) := by
          unfold Price
          rw [Nat.mul_add n (e*_),Nat.mul_add e (1+_),Nat.mul_add e 1,
            Nat.mul_one,Nat.mul_add e (2*A),← Nat.add_assoc e]
          ac_rfl
        _ ≤ n*(e*(4*v)+2*v) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ va) vb)
        _ = _ := by rw [Nat.add_mul (4*e)]; ac_rfl
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ ≤ t*(h*p) := Nat.mul_le_mul_left _ hp
      _ = t*h*p := (Nat.mul_assoc ..).symm
      _ ≤ n*((4*e+2)*v)*p := Nat.mul_le_mul_right _ (Nat.le_trans ht z)
      _ = _ := by ac_rfl
  rcases Nat.le_total ((B+1)*u) (A+1) with a|a
  · exact .inl (aux (Nat.le_refl _) a)
  · rw [Nat.mul_assoc (_*p) (B+1)]
    exact .inr (aux a (Nat.le_refl _))

theorem controlA (pe : 0<E) (pn : p^(3*E) ≤ n)
    (a : (A^2)^E*n ≤ C^E*n^E) :
    p^3*(A+1)^2 ≤ (4*(C+1))*n := by
  have z : p^3*A^2 ≤ C*n := by
    apply unpack _ _ E pe
    rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm _ ((A^2)^E),Nat.mul_pow]
    exact Nat.le_trans (Nat.mul_le_mul_left _ pn) a
  have x : A+1 ≤ 2*A ∨ A=0 := by omega
  rcases x with x|x
  · calc
      _ ≤ p^3*(2*A)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left x _)
      _ = 4*(p^3*A^2) := by rw [Nat.mul_pow,show 2^2=4 by decide]; ac_rfl
      _ ≤ 4*(C*n) := Nat.mul_le_mul_left _ z
      _ ≤ _ := by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · subst A
    have y : p^3 ≤ p^(3*E) := by rw [Nat.pow_mul]; exact Nat.le_pow pe
    rw [Nat.one_pow,Nat.mul_one]
    exact Nat.le_trans (Nat.le_trans y pn) (Nat.le_mul_of_pos_left _ (by omega))

theorem controlB (hn : 0<n) (b : B^8192 ≤ C^8192*n) :
    (B+1)^8192 ≤ (2*(C+1))^8192*n := by
  by_cases p : 0<B
  · calc
      _ ≤ (2*B)^8192 := Nat.pow_le_pow_left (by omega) _
      _ = 2^8192 * B^8192 := Nat.mul_pow ..
      _ ≤ 2^8192*(C^8192*n) := Nat.mul_le_mul_left _ b
      _ = (2*C)^8192*n := by rw [Nat.mul_pow,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  · have : B=0 := by omega
    rw [this,Nat.one_pow]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) hn

theorem scale (hn : 0<n) (pn : p^8192 ≤ n) (l : n ≤ p*M^2) : n^3 ≤ M^8 := by
  have y : p^4 ≤ p^8192 := by rw [show 8192 = 4*2048 by decide,Nat.pow_mul]; exact Nat.le_pow (by decide)
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = n^4 := by rw [Nat.mul_comm, ←Nat.pow_succ]
    _ ≤ (p*M^2)^4 := Nat.pow_le_pow_left l _
    _ = p^4*M^8 := by rw [Nat.mul_pow,←Nat.pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_trans y pn)

theorem gain (hn : 0<n) (pn : p^8192 ≤ n) (l : n ≤ p*M^2)
    (b : B^8192 ≤ C^8192*n) (mx : Top W M u) (e : t ≤ K*p*(B+1)*u) :
    n*t^8192 ≤ (K^8192*(2*(C+1))^8192*(W^512)^8)*M^8192 := by
  have y : u^8192*M^8 ≤ (W^512)^8*M^8192 := by
    have z := Nat.pow_le_pow_left mx.2.1 8
    rw [Nat.mul_pow,Nat.mul_pow (W^512),←Nat.pow_mul (u^2),←Nat.pow_mul u,←Nat.pow_mul (M^2),←Nat.pow_mul M] at z
    exact z
  calc
    _ ≤ n*(K*p*(B+1)*u)^8192 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)
    _ = n*(K^8192*p^8192*(B+1)^8192*u^8192) := by
      rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow]
    _ ≤ n*(K^8192*n*((2*(C+1))^8192*n)*u^8192) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ pn) (controlB hn b)))
    _ = K^8192*(2*(C+1))^8192*(u^8192*n^3) := by
      have sh (a b c : Nat) : n*(a*n*(b*n)*c) = a*b*(c*n^3) := by
        rw [Nat.pow_succ n,Nat.pow_two]; ac_rfl
      exact sh _ _ _
    _ ≤ K^8192*(2*(C+1))^8192*(u^8192*M^8) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (scale hn pn l))
    _ ≤ K^8192*(2*(C+1))^8192*((W^512)^8*M^8192) := Nat.mul_le_mul_left _ y
    _ = _ := (Nat.mul_assoc ..).symm

end UnitCircleNetwork.Occ

namespace UnitCircleNetwork.Occ

variable {C E K n p t u h e M A B W r R L : Nat}
set_option exponentiation.threshold 16384

/-- After r iterations, either t is already below the square-root threshold,
or an extra factor n has been saved at each iteration on the 8192nd power. -/
def Step (C n p r t : Nat) :=
  p*t^2 ≤ C*n ∨ n^r*t^8192 ≤ C*n^8192

theorem Step.mono (s : Step C n p r t) (l : C≤L) : Step L n p r t :=
  s.imp (fun v => Nat.le_trans v (Nat.mul_le_mul_right _ l))
    (fun v => Nat.le_trans v (Nat.mul_le_mul_right _ l))

theorem Step.base (lt : t≤n) : Step 1 n p 0 t := by
  right
  rw [Nat.pow_zero,Nat.one_mul,Nat.one_mul]
  exact Nat.pow_le_pow_left lt _

theorem Step.done (s : Step C n p 8192 t) (hn : 0<n) (pn : p≤n) :
    p*t^2 ≤ C*n := by
  rcases s with a|a
  · exact a
  · rw [Nat.mul_comm] at a
    have e := Nat.le_of_mul_le_mul_right a (Nat.pow_pos hn)
    have b : t^2≤t^8192 := by rw [show 8192=2*4096 by decide,Nat.pow_mul]; exact Nat.le_pow (by decide)
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.le_trans b e) pn

theorem advance {a b c : Nat} (g : n*a ≤ b*c) (h : n^r*c ≤ L*n^8192) :
    n^(r+1)*a ≤ (b*L)*n^8192 := by
  calc
    _ = n^r*(n*a) := by rw [Nat.pow_succ,Nat.mul_assoc]
    _ ≤ n^r*(b*c) := Nat.mul_le_mul_left _ g
    _ = b*(n^r*c) := by rw [←Nat.mul_assoc,Nat.mul_comm (n^r),Nat.mul_assoc]
    _ ≤ b*(L*n^8192) := Nat.mul_le_mul_left _ h
    _ = _ := (Nat.mul_assoc ..).symm

def boost (e C W L : Nat) := L + (4*e+2)^2*(4*(C+1)) +
  ((4*e+2)^8192*(2*(C+1))^8192*(W^512)^8)*L

theorem step (hn : 0<n) (hp : n ≤ h*p) (pe : 0<E)
    (le : p^(3*E) ≤ n) (pn : p^8192 ≤ n)
    (a : (A^2)^E*n ≤ C^E*n^E) (b : B^8192 ≤ C^8192*n)
    (ht : t*h ≤ Price n e A B u) (mx : Top W M u)
    (tm : t ≤ M) (s : Step L n p r M) :
    Step (boost e C W L) n p (r+1) t := by
  by_cases low : p*M^2 ≤ L*n
  · have a : p*t^2 ≤ L*n := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tm 2)) low
    exact Step.mono (.inl a : Step L n p (r+1) t)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  rcases price_bound ht hn hp with small|high
  · have a' := controlA pe le a
    have l : p*t^2 ≤ ((4*e+2)^2*(4*(C+1)))*n := by
      calc
        _ ≤ p*((4*e+2)*p*(A+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 2)
        _ = (4*e+2)^2*(p^3*(A+1)^2) := by
          rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_succ p 2]; ac_rfl
        _ ≤ (4*e+2)^2*(4*(C+1)*n) := Nat.mul_le_mul_left _ a'
        _ = _ := (Nat.mul_assoc ..).symm
    exact Step.mono (.inl l : Step _ n p (r+1) t)
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  · have hL : 1≤L ∨ L=0 := by omega
    have alt := s.resolve_left low
    have l : n ≤ p*M^2 := by
      rcases hL with l|l
      · exact Nat.le_trans (Nat.le_mul_of_pos_left _ l) (Nat.le_of_not_ge low)
      · rw [l,Nat.zero_mul] at alt
        have z : M=0 := by
          by_cases h : M=0
          · exact h
          · exact False.elim (Nat.not_lt_of_ge alt
              (Nat.mul_pos (Nat.pow_pos hn) (Nat.pow_pos (Nat.pos_of_ne_zero h))))
        exact False.elim (low (by rw [z,Nat.zero_pow (by decide),Nat.mul_zero];omega))
    have b' := gain hn pn l b mx high
    exact Step.mono (.inr (advance b' alt) : Step _ n p (r+1) t) (Nat.le_add_left _ _)

end UnitCircleNetwork.Occ

namespace UnitCircleNetwork.Occ
open Lean.Grind Chords Cutting T4 T4.QE Chords.T3Fiber
variable {F X Y Z : Type} [Field F] {S : RealSlice F} {H : X → Y → Z → Prop}
  {R : Realization F H} {n d e k M C h u E A B r p L W : Nat}

set_option exponentiation.threshold 16384

def Busy (H : X → Y → Z → Prop) (h : Nat) :=
  Dense H h ∧ Dense (rotH H) h ∧ Dense (rotH (rotH H)) h

def Transit (R : Realization F H) (aux : X → Pt F) (cost : Nat → Nat) :=
  ∀ d, Sends H R.q R.r d (cost d) ∧ Sends (swapH H) R.r R.q d (cost d) ∧
    Sends (swapH (rotH H)) aux R.r d (cost d)

def Band (p₀ : X → Pt F) (d C n p r : Nat) :=
  ∀ P, planes p₀ d P → ∀ l : List X, l.Nodup → (∀ y, y∈l → P y) →
    Step C n p r l.length

theorem Band.zero (l : Labels X n) (z : X → Pt F) : Band z d 1 n p 0 :=
  fun _ _ a b m => Step.base ((from_labels l _).list a b m)

theorem Band.cap {z : X → Pt F} (a : Band z d L n p r)
    (l : Labels X n) (mx : ∀ i, i≤n → Step L n p r i → i≤M) :
    Occup z d M := by
  intro P g
  exact AtMost.of_list (fun s k e => mx _ ((from_labels l P).list s k e) (a P g s k e))

theorem Band.done {z : X → Pt F} (a : Band z d L n p 8192)
    (hn : 0<n) (pn : p≤n) (l : Labels X n)
    (mx : ∀ i, i≤n → p*i^2 ≤ L*n → i≤M) : Occup z d M := by
  intro P g
  exact AtMost.of_list (fun s k e =>
    mx _ ((from_labels l P).list s k e) ((a P g s k e).done hn pn))

theorem oneStep [IsCharP F 0] (cl : Closed F) (big : Large F)
    (t : Table R S n) (hi : Dense (rotH H) h) (move : Sends H R.q R.r d e)
    (dk : d≤k) (ek : 2*e+1≤k)
    (cash : Wealth (Support R.r e) n A B)
    (out : Output S k W) (pos : 0<M) (mx : Top W M u)
    (qy : Occup R.q k M) (rz : Occup R.r k M)
    (hp : n ≤ h*p) (pe : 0<E)
    (le : p^(3*E) ≤ n) (pn : p^8192 ≤ n)
    (a : (A^2)^E*n ≤ C^E*n^E) (b : B^8192 ≤ C^8192*n)
    (s : Step L n p r M) : Band R.q d (boost e C W L) n p (r+1) := by
  intro P g l nd mem
  have qd : planes R.q k P := by
    obtain ⟨f,i,j,rfl⟩ := g
    exact ⟨f,upPlane i dk,j,rfl⟩
  have cost := moveCost cl big t hi move dk ek cash out pos mx qy rz g nd mem
  exact step t.pos hp pe le pn a b cost mx ((qy _ qd).list l nd mem) s

theorem iterate [IsCharP F 0] (D : Grid.Split S) (big : Large F)
    (out : ∀ d, ∃ W, Output S d W) (cost : Nat → Nat) (r d : Nat) :
    ∃ L K : Nat, 0<L ∧ 0<K ∧
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {R : Realization F H} {aux : X → Pt F} {n h p : Nat},
      Table R S n → Busy H h → Transit R aux cost → n ≤ h*p → 0<p → p^K ≤ n →
        Band R.q d L n p r ∧ Band R.r d L n p r := by
  induction r generalizing d with
  | zero =>
    refine ⟨1,1,by decide,by decide,?_⟩
    intro X Y Z H R aux n h p t _ _ _ _ _
    exact ⟨Band.zero (Classical.choice t.ys) _,Band.zero (Classical.choice t.zs) _⟩
  | succ r ih =>
    let e := cost d
    let k := d+(2*e+1)
    obtain ⟨L,K,pl,_,old⟩ := ih k
    obtain ⟨W,g⟩ := out k
    obtain ⟨E,C,pe,money⟩ := resources D big e 8192 (by decide)
    refine ⟨boost e C W L,K+3*E+8192,?_,by omega,?_⟩
    · exact Nat.lt_of_lt_of_le pl (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    intro X Y Z H R aux n h p t busy mv hp pp pn
    have le (u : Nat) (b : u≤K+3*E+8192) : p^u ≤ n :=
      Nat.le_trans (Nat.pow_le_pow_right pp b) pn
    obtain ⟨y,z⟩ := old t busy mv hp pp (le _ (by omega))
    obtain ⟨M,b,_,ma⟩ := largest (Step L n p r) (by left; simp) n
    have pm : 0<M := by
      apply ma 1 t.pos
      left
      rw [Nat.one_pow,Nat.mul_one]
      have v := le 1 (by omega)
      rw [Nat.pow_one] at v
      exact Nat.le_trans v (Nat.le_mul_of_pos_left _ pl)
    obtain ⟨u,um⟩ := top W M
    have qy := y.cap (Classical.choice t.ys) ma
    have rz := z.cap (Classical.choice t.zs) ma
    obtain ⟨A,B,c,a,b'⟩ := money R.r t.pos (Classical.choice t.zs) t.sep.inj.2.2
    obtain ⟨A',B',c',a',b''⟩ := money R.q t.pos (Classical.choice t.ys) t.sep.inj.2.1
    obtain ⟨move,reverse,_⟩ := mv d
    exact ⟨oneStep D.closed big t busy.2.1 move (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      c g pm um qy rz hp pe (le _ (by omega)) (le _ (by omega)) a b' b,
      oneStep D.closed big (swapTable t) busy.2.2.swap reverse (Nat.le_add_right _ _)
        (Nat.le_add_left _ _) c' g pm um rz qy hp pe (le _ (by omega))
        (le _ (by omega)) a' b'' b⟩

end UnitCircleNetwork.Occ

namespace UnitCircleNetwork.Occ
open Lean.Grind Chords Cutting T4 T4.QE Chords.T3Fiber
variable {F X Y Z : Type} [Field F] {S : RealSlice F} {H : X → Y → Z → Prop}
  {R : Realization F H} {n d e k M C h u E A B r p L W : Nat}

theorem Occup.down {q : X → Pt F} (a : Occup q d M) (le : e≤d) (cost : M≤W) :
    Occup q e W := by
  rintro _ ⟨f,t,v,rfl⟩
  exact (a _ ⟨f,upPlane t le,v,rfl⟩).increase cost

theorem Occup.tight {q : X → Pt F} (a : Occup q d M) (f : Pt F → F) (t : Plane d f)
    (v : ∃ z, f z≠0) : AtMost (fun x => f (q x)=0) M := a _ ⟨f,t,v,rfl⟩

theorem oneHop (lat : Latin H) (xs : Labels X n) (g : Dense (rotH H) h)
    {q : Y → Pt F} {r : Z → Pt F} (move : Sends H q r d e) (cap : Occup r e M)
    (hn : 0<n) (hp : n ≤ h*p) : Occup q d (M*p) := by
  rintro _ ⟨f,u,v,rfl⟩
  let P := fun y => f (q y)=0
  have row (x : X) : AtMost (fun t : Y × Z => H x t.1 t.2 ∧ P t.1) M := by
    obtain ⟨l,w,b,i⟩ := move x f u v
    exact (block_cap (x:=x) (P:=P) lat (cap.tight l w b)).weaken
      fun t z => ⟨z.1,z.2,i _ _ z.1 z.2⟩
  have upper : AtMost (fun w : X × Y × Z => H w.1 w.2.1 w.2.2 ∧ P w.2.1) (n*M) :=
    (T4.rows (Q:=fun x (t : Y × Z) => H x t.1 t.2 ∧ P t.1)
      (from_labels xs (fun _ => True)) (fun x _ => row x)).weaken fun _ z => ⟨trivial,z⟩
  apply AtMost.of_list
  intro l a b
  have z := mass g upper a b
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    _ ≤ l.length * (h*p) := Nat.mul_le_mul_left _ hp
    _ = l.length * h * p := (Nat.mul_assoc ..).symm
    _ ≤ n*M*p := Nat.mul_le_mul_right _ z
    _ = _ := by ac_rfl

set_option exponentiation.threshold 16384

theorem ratio (D : Grid.Split S) [IsCharP F 0] (big : Large F)
    (out : ∀ d, ∃ W, Output S d W) (cost : Nat → Nat) (d : Nat) :
    ∃ L E : Nat, 0<L ∧ 0<E ∧
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {R : Realization F H}
      {aux : X → Pt F} {n h p : Nat},
      Table R S n → Busy H h → Transit R aux cost → n ≤ h*p → 0<p → p^E ≤ n →
      ∃ U, p*U^2 ≤ L*n ∧ Occup aux d U ∧ Occup R.q d U ∧ Occup R.r d U := by
  let k := d+cost d
  obtain ⟨L,K,pl,pk,b⟩ := iterate D big out cost 8192 k
  refine ⟨L,3*K,pl,Nat.mul_pos (by decide) pk,?_⟩
  intro X Y Z H R aux n h p t busy mv hp pp pn
  rw [Nat.pow_mul] at pn
  have cap : p^3≤n := Nat.le_trans (Nat.le_pow pk) pn
  have h3 := Nat.le_trans hp (Nat.mul_le_mul_left _ (Nat.le_pow (by decide : 0<3)))
  obtain ⟨a,c⟩ := b t busy mv h3 (Nat.pow_pos pp) pn
  obtain ⟨M,z,_,bd⟩ := largest (fun i => p^3*i^2 ≤ L*n) (by simp) n
  have q := a.done t.pos cap (Classical.choice t.ys) bd
  have r := c.done t.pos cap (Classical.choice t.zs) bd
  have le : M ≤ M*p := Nat.le_mul_of_pos_right _ pp
  have w : Occup R.r (cost d) M := r.down (Nat.le_add_left _ _) (Nat.le_refl _)
  have x := oneHop (H:=swapH (rotH H)) t.lat.rot.swap (Classical.choice t.ys)
    busy.1.swap (mv d).2.2 w t.pos hp
  refine ⟨M*p,?_,x,q.down (Nat.le_add_right _ _) le,r.down (Nat.le_add_right _ _) le⟩
  calc
    _ = p^3*M^2 := by rw [Nat.mul_pow,Nat.pow_succ p 2]; ac_rfl
    _ ≤ _ := z

theorem save (hn : n < (2*p)^E) (z : p*u ≤ L*n) :
    u^E*n ≤ (2*L)^E*n^E := by
  calc
    _ ≤ u^E * (2*p)^E := Nat.mul_le_mul_left _ (Nat.le_of_lt hn)
    _ = (2*(p*u))^E := by rw [←Nat.mul_pow]; congr 1; ac_rfl
    _ ≤ (2*(L*n))^E := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ z) _
    _ = _ := by rw [←Nat.mul_assoc,Nat.mul_pow]

/-- The finite occupancy alternative; the constants precede n, the physical table
and the auxiliary assignment. Only the same-axis Sends input mentions aux. -/
theorem occupancy [IsCharP F 0] (D : Grid.Split S) (big : Large F)
    (out : ∀ d, ∃ W, Output S d W) (cost : Nat → Nat) (d : Nat) :
    ∃ E C : Nat, 0<E ∧ 0<C ∧
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {R : Realization F H}
      {aux : X → Pt F} {n h : Nat},
      Table R S n → Busy H h → Transit R aux cost →
      h^E*n ≤ C^E*n^E ∨
      ∃ U, (U^2)^E*n ≤ C^E*n^E ∧ Occup aux d U ∧ Occup R.q d U ∧ Occup R.r d U := by
  obtain ⟨L,E,pl,pe,b⟩ := ratio D big out cost d
  refine ⟨E,2*L,pe,Nat.mul_pos (by decide) pl,?_⟩
  intro X Y Z H R aux n h t busy mv
  obtain ⟨p,pp,pn,up⟩ := root_scale t.pos pe
  by_cases hp : n ≤ h*p
  · obtain ⟨U,z,extra⟩ := b t busy mv hp pp pn
    exact .inr ⟨U,save up z,extra⟩
  · left
    apply save up
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.le_of_not_ge hp) (Nat.le_mul_of_pos_left _ pl)

end UnitCircleNetwork.Occ

namespace UnitCircleNetwork.Occ.Prune
open T4
variable {X Y Z : Type} {n m k i h t : Nat} {H : X → Y → Z → Prop}
  {L : X → Prop} {P : Y → Prop} {Q : Z → Prop}


def live (H : X → Y → Z → Prop) (L : X → Prop) (P : Y → Prop) (Q : Z → Prop)
    (a : X × Y × Z) := L a.1 ∧ P a.2.1 ∧ Q a.2.2 ∧ entries H a

def Package (H : X → Y → Z → Prop) (L : X → Prop) (P : Y → Prop) (Q : Z → Prop)
    (h m : Nat) :=
  ∃ A B C, Dense (subH H A B C) (h+1) ∧ Dense (rotH (subH H A B C)) (h+1) ∧
    Dense (rotH (rotH (subH H A B C))) (h+1) ∧
    ∀ t, AtMost (entries (subH H A B C)) t → AtMost (live H L P Q) (m*h+t)

theorem transport (u : AtMost (entries (subH H L P Q)) t) :
    AtMost (live H L P Q) t := by
  obtain ⟨f,j⟩ := u
  refine ⟨fun w => f ⟨(⟨w.val.1,w.property.1⟩,⟨w.val.2.1,w.property.2.1⟩,
    ⟨w.val.2.2,w.property.2.2.1⟩),w.property.2.2.2⟩,?_⟩
  intro x y e
  exact Subtype.ext (congrArg
    (fun z : {x // L x} × {y // P y} × {z // Q z} => (z.1.val,z.2.1.val,z.2.2.val))
    (congrArg Subtype.val (j e)))

theorem rotate (p : Package (rotH H) P Q L h m) : Package H L P Q h m := by
  obtain ⟨B,C,A,b,c,a,f⟩ := p
  refine ⟨A,B,C,a,b,c,?_⟩
  intro t z
  have q : AtMost (entries (subH (rotH H) B C A)) t :=
    AtMost.pull (fun w => (w.2.2,w.1,w.2.1))
      (fun _ _ e => congrArg (fun z => (z.2.1,z.2.2,z.1)) e) (fun _ e => e) z
  exact AtMost.pull (fun a => (a.2.1,a.2.2,a.1))
    (fun _ _ e => congrArg (fun z => (z.2.2,z.1,z.2.1)) e)
    (fun _ w => ⟨w.2.1,w.2.2.1,w.1,w.2.2.2⟩) (f t q)

theorem erase {x : X} (p : AtMost L n) (a : L x) :
    AtMost (fun y => L y ∧ y≠x) (n-1) ∧ 0<n := by
  have h := p.list [x] (by simp) (by simpa)
  have nz : 0<n := h
  refine ⟨?_,nz⟩
  apply AtMost.of_list
  intro l d t
  have z := p.list (x::l) (List.nodup_cons.mpr
    ⟨fun b => (t _ b).2 rfl,d⟩) (fun y b => (List.mem_cons.mp b).elim
      (fun e => e.symm ▸ a) (fun h => (t _ h).1))
  simp only [List.length_cons] at z
  omega

theorem blockLoss {x : {x // L x}} (b : ¬heavy (subH H L P Q) (h+1) 1 x) :
    AtMost (fun a => live H L P Q a ∧ a.1=x.val) h := by
  have u : AtMost (fun a : {y // P y} × {z // Q z} =>
      subH H L P Q x a.1 a.2) h := by
    apply AtMost.of_list
    intro l d e
    apply Nat.le_of_not_gt
    intro w
    exact b ⟨l,d,e,by rwa [Nat.mul_one]⟩
  obtain ⟨f,j⟩ := u
  refine ⟨fun a => f ⟨(⟨a.val.2.1,a.property.1.2.1⟩,⟨a.val.2.2,a.property.1.2.2.1⟩),
       show H x.val a.val.2.1 a.val.2.2 from Eq.mp (congrArg (fun x => H x a.val.2.1 a.val.2.2) a.property.2) a.property.1.2.2.2⟩,?_⟩
  intro a b e
  exact Subtype.ext (Prod.ext (a.property.2.trans b.property.2.symm)
    (congrArg (fun z : {y // P y} × {z // Q z} => (z.1.val,z.2.val))
      (congrArg Subtype.val (j e))))

end UnitCircleNetwork.Occ.Prune
namespace UnitCircleNetwork.Occ.Prune
open T4
variable {X Y Z : Type} {n m k i h t : Nat} {H : X → Y → Z → Prop}
  {L : X → Prop} {P : Y → Prop} {Q : Z → Prop}


def Solve (h j : Nat) :=
  ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {L : X → Prop} {P : Y → Prop}
    {Q : Z → Prop} {n m k : Nat}, AtMost L n → AtMost P m → AtMost Q k →
    n+m+k=j → Package H L P Q h j

theorem drop (ih : ∀ j, j<i → Solve h j) (a : AtMost L n) (b : AtMost P m)
    (c : AtMost Q k) (e : n+m+k=i) (z : ¬Dense (subH H L P Q) (h+1)) :
    Package H L P Q h i := by
  have miss : ∃ x, ¬heavy (subH H L P Q) (h+1) 1 x :=
    Classical.byContradiction (fun g => z (fun x => Classical.byContradiction
      (fun y => g ⟨x,y⟩)))
  obtain ⟨x,bad⟩ := miss
  obtain ⟨next,nz⟩ := erase a x.property
  obtain ⟨A,B,C,j,l,v,w⟩ := ih (i-1) (by omega) (H:=H) next b c (by omega)
  refine ⟨A,B,C,j,l,v,?_⟩
  intro t u
  have ub := (blockLoss bad).union (w t u)
  have len : h+((i-1)*h+t)=i*h+t := by
    have a : i-1+1=i := by omega
    have q := congrArg (·*h) a
    rw [Nat.succ_mul] at q
    omega
  rw [len] at ub
  apply ub.weaken
  intro a live
  by_cases g : a.1=x.val
  · exact .inl ⟨live,g⟩
  exact .inr ⟨⟨live.1,g⟩,live.2⟩

theorem solve (h i : Nat) : Solve h i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro X Y Z H L P Q n m k a b c e
    by_cases p : Dense (subH H L P Q) (h+1)
    · by_cases q : Dense (rotH (subH H L P Q)) (h+1)
      · by_cases r : Dense (rotH (rotH (subH H L P Q))) (h+1)
        · exact ⟨L,P,Q,p,q,r,fun t u => (transport u).increase (Nat.le_add_left _ _)⟩
        · exact rotate (rotate (drop ih c a b (by omega) r))
      · exact rotate (drop ih b c a (by omega) q)
    exact drop ih a b c e p

theorem prune (H : X → Y → Z → Prop) (xs : Labels X n) (ys : Labels Y n)
    (zs : Labels Z n) (h : Nat) :
    ∃ A B C, Busy (subH H A B C) (h+1) ∧
      ∀ t, AtMost (entries (subH H A B C)) t → AtMost (entries H) (3*n*h+t) := by
  obtain ⟨A,B,C,a,b,c,f⟩ := solve h (3*n) (H:=H)
    (from_labels xs (fun _ => True)) (from_labels ys (fun _ => True))
    (from_labels zs (fun _ => True)) (by omega)
  exact ⟨A,B,C,⟨a,b,c⟩,fun t v => (f t v).weaken
    (fun _ y => ⟨trivial,trivial,trivial,y⟩)⟩

end UnitCircleNetwork.Occ.Prune

#check UnitCircleNetwork.T4.QE.pairBudget
#print axioms UnitCircleNetwork.T4.QE.pairBudget
#check UnitCircleNetwork.Cutting.richSources
#print axioms UnitCircleNetwork.Cutting.richSources
#check UnitCircleNetwork.Occ.subtable
#print axioms UnitCircleNetwork.Occ.subtable
#check UnitCircleNetwork.Occ.moveCost
#print axioms UnitCircleNetwork.Occ.moveCost
#check UnitCircleNetwork.Occ.iterate
#print axioms UnitCircleNetwork.Occ.iterate
#check UnitCircleNetwork.Occ.Occup.tight
#print axioms UnitCircleNetwork.Occ.Occup.tight
#check UnitCircleNetwork.Occ.oneHop
#print axioms UnitCircleNetwork.Occ.oneHop
#check UnitCircleNetwork.Occ.ratio
#print axioms UnitCircleNetwork.Occ.ratio
#check UnitCircleNetwork.Occ.occupancy
#print axioms UnitCircleNetwork.Occ.occupancy
#check UnitCircleNetwork.Occ.Prune.prune
#print axioms UnitCircleNetwork.Occ.Prune.prune
