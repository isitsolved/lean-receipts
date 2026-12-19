import A1Compress104

/-! Bounded jet compression at arbitrary finite order. -/

namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101 CapVal101
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {α E : Type} {V : Finset α} {A : Finset E}
    {s : E→Finset α} {P : α→F×F} {C : E→F×F} {D B h k : ℕ}

def det (u v:F×F) := u.2*v.1-u.1*v.2
def value (u v:F×F) := u.2*v.1+u.1*v.2

theorem axis {u v : F×F} (a:u.1*u.2=1) (b:v.1*v.2=1) (z:det u v=0) :
    u = v ∨ u = -v := by
  have h : u.1^2=v.1^2 := by
    unfold det at z
    linear_combination -u.1*v.1*z + v.1^2*a - u.1^2*b
  have nz : u.1 ≠ 0 := left_ne_zero_of_mul (a.trans_ne one_ne_zero)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · left
    exact Prod.ext e (mul_left_cancel₀ nz (a.trans (by rw [e,b])))
  · right
    refine Prod.ext e (mul_left_cancel₀ nz (a.trans ?_))
    rw [e,Prod.snd_neg,neg_mul_neg,b]

theorem axis_free {x y z : F×F} (a:unit x z) (b:unit y z) (n:x≠y)
    (d:chord x y ≠ 4) : det (x-z) (y-z) ≠ 0 := by
  intro eq
  rcases axis (u:=x-z) (v:=y-z) a b eq with e|e
  · exact n (sub_left_inj.mp e)
  apply d
  have r : x-y=(x-z)+(x-z) := by rw [e];rw [←e]; exact
    (show x-y = (x-z)-(y-z) by abel).trans (by rw [e];abel)
  change (x-y).1*(x-y).2=4
  rw [r]
  change ((x-z).1+(x-z).1)*((x-z).2+(x-z).2) = _
  change (x-z).1*(x-z).2=1 at a
  linear_combination 4*a

variable [DecidableEq α]

theorem many_lines (phys:Physical A s V P C) (i:α) {U:Finset E}
    (sub:U⊆starAt A s i) (many:3≤U.card) :
    ∃ e∈U,∃ f∈U,det (P i-C e) (P i-C f)≠0 := by
  obtain ⟨e,he⟩ := card_pos.mp (by omega : 0<U.card)
  have inc (f) (hf:f∈U) := mem_filter.mp (sub hf)
  have line (f) (hf:f∈U) : (P i-C f).1*(P i-C f).2=1 :=
    phys.hit _ (inc _ hf).1 _ (inc _ hf).2
  by_contra! no
  have cover : U.card ≤ ({C e,P i+P i-C e}:Finset (F×F)).card := by
    apply card_le_card_of_injOn C
    · intro f hf
      rcases axis (line f hf) (line e he) (no _ hf _ he) with d|d
      · exact mem_insert.mpr (.inl (sub_right_inj.mp d))
      · refine mem_insert.mpr (.inr (mem_singleton.mpr ?_))
        calc
          _ = P i-(P i-C f) := by abel
          _ = _ := by rw [d];abel
    exact fun _ v _ w => phys.centers (inc _ v).1 (inc _ w).1
  have m := card_insert_le (C e) ({P i+P i-C e}:Finset (F×F))
  rw [card_singleton] at m
  omega

end
end Erdos104.A2


namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101 CapVal101
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {α E : Type} {V : Finset α} {A : Finset E}
    {s : E→Finset α} {P : α→F×F} {C : E→F×F} {D B h k : ℕ}

variable [Algebra RF F] [FiniteDimensional RF F]

def short (B:ℕ) (u:F×F) := height u.1≤B ∧ height u.2≤B

theorem short.minus {u v:F×F} (a:short B u) (b:short B v) : short (2*B) (u-v) := by
  rw [two_mul]
  exact ⟨(sizeH_sub _ _ _).trans (Nat.add_le_add a.1 b.1),
    (sizeH_sub _ _ _).trans (Nat.add_le_add a.2 b.2)⟩

theorem short.minor {u v:F×F} (a:short B u) (b:short B v) : height (det u v)≤4*B := by
  unfold det
  apply (sizeH_sub _ _ _).trans
  exact (Nat.add_le_add ((sizeH_mul _ _ _).trans (Nat.add_le_add a.2 b.1))
    ((sizeH_mul _ _ _).trans (Nat.add_le_add a.1 b.2))).trans (by omega)

structure Chassis (A : Finset E) (s:E→Finset α) (V:Finset α)
    (P:α→F×F) (C:E→F×F) (B:ℕ) : Prop where
  phys : Physical A s V P C
  good : ∀e∈A,∀i∈s e,∀j∈s e,i≠j → chord (P i) (P j) ≠ 4
  points : ∀i∈V,short B (P i)
  centers : ∀e∈A,short B (C e)

variable [DecidableEq α]
variable {e:E}

omit [DecidableEq α] in
theorem Chassis.indep (a:Chassis A s V P C B) (he:e∈A) {i j:α}
    (hi:i∈s e) (hj:j∈s e) (ne:i≠j) (hv:s e ⊆ V) :
    det (P i-C e) (P j-C e) ≠ 0 :=
  axis_free (a.phys.hit e he _ hi) (a.phys.hit e he _ hj)
    (fun q => ne (a.phys.vertices (hv hi) (hv hj) q)) (a.good e he i hi j hj ne)

theorem Chassis.factor (a:Chassis A s V P C B) (he:e∈A) (hv:s e ⊆ V)
    (card:(s e).card=3) :
    ∃ d : α→F,(∀i∈s e,d i≠0 ∧ height (d i)≤8*B) ∧
      ∀ w:F×F, ∑ i∈s e,d i * value (P i-C e) w = 0 := by
  obtain ⟨x,y,z,xy,xz,yz,t⟩ := card_eq_three.mp card
  have dx : x∈s e := by simp [t]
  have dy : y∈s e := by simp [t]
  have dz : z∈s e := by simp [t]
  let g (i j:α) := det (P i-C e) (P j-C e)
  have h {i j} (hi:i∈s e) (hj:j∈s e) (ne:i≠j) :
      g i j ≠ 0 ∧ height (g i j)≤8*B :=
    ⟨a.indep he hi hj ne hv, ((short.minus (a.points i (hv hi)) (a.centers e he)).minor
      (short.minus (a.points j (hv hj)) (a.centers e he))).trans (by omega)⟩
  refine ⟨fun i => if i=x then g y z else if i=y then g z x else g x y,?_,?_⟩
  · intro i hi
    dsimp only
    split
    · exact h dy dz yz
    split
    · exact h dz dx xz.symm
    exact h dx dy xy
  intro w
  rw [t,sum_insert (by simp [xy,xz]),sum_pair yz]
  simp only [ite_true,if_neg xy.symm,if_neg xz.symm,if_neg yz.symm,g,det,value]
  ring

end
end Erdos104.A2


namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101 CapVal101
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {α E : Type} {V : Finset α} {A : Finset E}
    {s : E→Finset α} {P : α→F×F} {C : E→F×F} {D B h k : ℕ}

def split (u:F×F) (i:Fin 2) := if i=0 then u.1 else u.2
def linear (p c:F×F) (d:F) (i:Fin 2) := if i=0 then (p.2-c.2)*d else (p.1-c.1)*d

variable [Algebra RF F] [FiniteDimensional RF F]

variable [DecidableEq α] {δ : Type} [Fintype δ] {y:δ→F}
  {Q:α→F×F} {Z:E→F×F}

def wave (P:α→F×F) (C:E→F×F) (d:(e:E)→e∈A→α→F)
    (e:E) (i:α) (j:Fin 2) :=
  if he:e∈A then linear (P i) (C e) (d e he i) j else 0
def due (h B:ℕ) := 3*(h+8*B)+10*B

theorem Chassis.system (a:Chassis A s V P C B)
    (hv:∀e∈A,s e ⊆ V) (tri:∀e∈A,(s e).card=3)
    (eq:∀e∈A,∀i∈s e,Form y h (value (P i-C e) (Q i-Z e))) :
    ∃ c:E→α→Fin 2→F,System (fun i=>split (Q i)) y c V A s (due h B) := by
  choose d non vanish using fun e (he:e∈A) => a.factor he (hv e he) (tri e he)
  let c : E→α→Fin 2→F := wave (A:=A) P C d
  have w (e) (he:e∈A) (i j) : c e i j=linear (P i) (C e) (d e he i) j := by
    simp only [c,wave,dif_pos he]
  refine ⟨c,?_,?_,?_⟩
  · intro e he i hi j
    have r := (a.points _ (hv _ he hi)).minus (a.centers _ he)
    rw [w _ he]
    unfold linear
    split
    · exact ((sizeH_mul _ _ _).trans (Nat.add_le_add r.2 (non e he i hi).2)).trans
        (by unfold due;omega)
    exact ((sizeH_mul _ _ _).trans (Nat.add_le_add r.1 (non e he i hi).2)).trans
      (by unfold due;omega)
  · intro e he
    have r := Form.sum (s:=s e) (fun i hi => (eq e he i hi).mul (non e he i hi).2)
    rw [tri e he] at r
    have g : (∑ i∈s e,row (fun i=>split (Q i)) c e i) =
        ∑ i∈s e,value (P i-C e) (Q i-Z e) * d e he i := by
      rw [←sub_zero (∑ i∈s e,row (fun i=>split (Q i)) c e i),←vanish e he (Z e),←sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [row,w _ he,linear,split,value,Prod.fst_sub,Prod.snd_sub,ite_true,
        show (1:Fin 2)≠0 by decide,ite_false]
      ring
    rw [g]
    exact r.mono (by unfold due;omega)
  intro i _ U sub many
  obtain ⟨e,he,f,hf,x⟩ := many_lines a.phys i sub many
  obtain ⟨u,v⟩ := mem_filter.mp (sub he)
  obtain ⟨m,n⟩ := mem_filter.mp (sub hf)
  refine ⟨e,he,f,hf,?_⟩
  have nz := mul_ne_zero x (mul_ne_zero (non e u i v).1 (non f m i n).1)
  convert nz using 1
  simp only [w e u,w f m,linear,det,Prod.fst_sub,Prod.snd_sub,ite_true,
    show (1:Fin 2)≠0 by decide,ite_false]
  ring

end
end Erdos104.A2


namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101 CapVal101
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {α E : Type} {V : Finset α} {A : Finset E}
    {s : E→Finset α} {P : α→F×F} {C : E→F×F} {D B h k : ℕ}

variable [Algebra RF F] [FiniteDimensional RF F]

variable [DecidableEq α] {δ : Type} [Fintype δ] {y:δ→F}
  {Q:α→F×F} {Z:E→F×F}

variable {β:Type} [Fintype β] {b:β→F}

def fits (b:β→F) (h:ℕ) (u:F×F) := Form b h u.1 ∧ Form b h u.2

omit [DecidableEq α] in
theorem fits.valueAt {u v:F×F} (a:fits b h u) (z:short B v) :
    Form b (2*(h+B)) (value v u) := by
  rw [two_mul]
  simpa only [value,mul_comm u.1 v.2,mul_comm u.2 v.1] using (a.1.mul z.2).add (a.2.mul z.1)

omit [DecidableEq α] in
theorem fits.solve {u v w:F×F} (x:short B u) (z:short B v) (g:det u v≠0)
    (e:Form b h (value u w)) (f:Form b h (value v w)) : fits b (2*(h+B)+4*B) w := by
  rw [two_mul]
  constructor
  · have r := ((e.mul z.1).sub (f.mul x.1)).div (x.minor z)
    convert r using 1
    apply (eq_div_iff g).mpr
    unfold det value
    ring
  · have r := ((f.mul x.2).sub (e.mul z.2)).div (x.minor z)
    convert r using 1
    apply (eq_div_iff g).mpr
    unfold det value
    ring

def bill (n h B k:ℕ) := 2*(2*(k+2*B) + n*(k+h) + 2*B)+4*(2*B)

theorem Chassis.centers_fit (a:Chassis A s V P C B)
    (hv:∀e∈A,s e ⊆ V) (tri:∀e∈A,(s e).card=3)
    (eq:∀e∈A,∀i∈s e,Form y h (value (P i-C e) (Q i-Z e)))
    (used:∀j,Form b k (y j)) (low:∀i∈V,fits b k (Q i)) :
    ∀e∈A,fits b (bill (Fintype.card δ) h B k) (Z e) := by
  intro e he
  obtain ⟨x,w,z,ne,_,_,t⟩ := card_eq_three.mp (tri e he)
  have hx : x∈s e := by simp [t]
  have hw : w∈s e := by simp [t]
  have short₀ (i) (hi:i∈s e) := (a.points i (hv e he hi)).minus (a.centers e he)
  unfold bill
  apply fits.solve (short₀ _ hx) (short₀ _ hw) (a.indep he hx hw ne (hv e he))
  · have r := ((low _ (hv _ he hx)).valueAt (short₀ _ hx)).sub ((eq _ he _ hx).transfer used)
    convert r using 1
    simp only [value,Prod.fst_sub,Prod.snd_sub]
    ring
  · have r := ((low _ (hv _ he hw)).valueAt (short₀ _ hw)).sub ((eq _ he _ hw).transfer used)
    convert r using 1
    simp only [value,Prod.fst_sub,Prod.snd_sub]
    ring

end
end Erdos104.A2


namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101 CapVal101
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {α E : Type} {V : Finset α} {A : Finset E}
    {s : E→Finset α} {P : α→F×F} {C : E→F×F} {D B h k : ℕ}

variable [Algebra RF F] [FiniteDimensional RF F]

variable [DecidableEq α] {δ : Type} [Fintype δ] {y:δ→F}
  {Q:α→F×F} {Z:E→F×F}

omit [DecidableEq α] in
theorem pad {n:ℕ} (hδ:Fintype.card δ≤n) (f:δ→F) :
    ∃ g:Fin n→F,∀ j,Form g 0 (f j) := by
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card δ≤Fintype.card (Fin n) by simpa using hδ)
  exact ⟨Function.extend l f (fun _ => 0),fun i =>
    Form.found ⟨l i,l.injective.extend_apply _ _ i⟩⟩

def rowBudget (n D h B:ℕ) :=
  (labels n D) * (coefficientCost n D * due h B)

def oneBudget (n D h B:ℕ) :=
  rowBudget n D h B + bill n h B (rowBudget n D h B)

variable [Algebra ℂ F] [IsScalarTower ℂ RF F]

theorem Chassis.one (a:Chassis A s V P C B)
    (data:Data V A s D) (tri:∀e∈A,(s e).card=3)
    (z:F) (hz:0<height z) (bz:height z≤B)
    (eq:∀e∈A,∀i∈s e,Form y h (value (P i-C e) (Q i-Z e))) :
    ∃ b:Fin (labels (Fintype.card δ) D)→F,
      (∀i∈V,fits b (oneBudget (Fintype.card δ) D h B) (Q i)) ∧
      (∀e∈A,fits b (oneBudget (Fintype.card δ) D h B) (Z e)) := by
  obtain ⟨c,sys⟩ := a.system data.inc tri eq
  obtain ⟨β,inst,b,card,ys,xs⟩ := (data.compress sys z hz
    (bz.trans (by unfold due;omega))).lift
  obtain ⟨g,fill⟩ := pad card b
  have safe {x:F} (r:Form b (coefficientCost (Fintype.card δ) D * due h B) x) :
      Form g (rowBudget (Fintype.card δ) D h B) x := by
    have w := r.transfer fill
    rw [zero_add] at w
    exact w.mono (Nat.mul_le_mul_right _ card)
  have low (i) (hi:i∈V) : fits g (rowBudget (Fintype.card δ) D h B) (Q i) :=
    ⟨safe (xs i hi 0),safe (xs i hi 1)⟩
  refine ⟨g,fun i hi => ⟨(low i hi).1.mono (Nat.le_add_right _ _),
    (low i hi).2.mono (Nat.le_add_right _ _)⟩,?_⟩
  intro e he
  have u := a.centers_fit data.inc tri eq (fun j => safe (ys j)) low e he
  exact ⟨u.1.mono (Nat.le_add_left _ _),u.2.mono (Nat.le_add_left _ _)⟩

end
end Erdos104.A2


namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101 CapVal101
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {α E : Type} {V : Finset α} {A : Finset E}
    {s : E→Finset α} {P : α→F×F} {C : E→F×F} {D B h k : ℕ}

def passes (k : ℕ) (p c : ℕ→F×F) : Prop :=
  ∀ i < k, (∑ j ∈ Finset.range (i+1),
    ((p j).1-(c j).1)*((p (i-j)).2-(c (i-j)).2)) = if i=0 then 1 else 0

def doubled {δ:Type} (y:δ→F) (i:δ×δ) := y i.1*y i.2

variable [Algebra RF F] [FiniteDimensional RF F]

variable {δ : Type} [Fintype δ] {y:δ→F} {p c:ℕ→F×F} {r:ℕ}

theorem product {x z:F} (a:Form y h x) (b:Form y k z) :
    Form (doubled y) (h+k) (x*z) := by
  obtain ⟨f,u,rfl⟩ := a
  obtain ⟨g,v,rfl⟩ := b
  refine ⟨fun i => f i.1*g i.2,fun _ => (sizeH_mul _ _ _).trans
    (Nat.add_le_add (u _) (v _)),?_⟩
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold doubled
  ring

theorem lower (eq:passes r p c) (lt:k+1<r)
    (hp:∀j≤k,fits y h (p j)) (hc:∀j≤k,fits y h (c j)) :
    Form (doubled y) (k*(4*h)) (value (p 0-c 0) (p (k+1)-c (k+1))) := by
  have a := eq (k+1) lt
  rw [sum_range_succ,sum_range_succ',Nat.sub_self,Nat.sub_zero,if_neg (by omega)] at a
  let f (j:ℕ) := ((p (j+1)).1-(c (j+1)).1)*((p (k+1-(j+1))).2-(c (k+1-(j+1))).2)
  have g : Form (doubled y) ((range k).card*(4*h)) (∑ j∈range k, f j) := by
    apply Form.sum
    intro j hj
    have := mem_range.mp hj
    have l : j+1≤k := by omega
    have t : k+1-(j+1) ≤ k := by omega
    exact (product ((hp _ l).1.sub (hc _ l).1) ((hp _ t).2.sub (hc _ t).2)).mono (by omega)
  rw [card_range] at g
  have m := (Form.zero (doubled y) 0).sub g
  rw [zero_add] at m
  convert m using 1
  simp only [value,Prod.fst_sub,Prod.snd_sub,f]
  linear_combination a

end
end Erdos104.A2


namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101 CapVal101
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {α E : Type} {V : Finset α} {A : Finset E}
    {s : E→Finset α} {P : α→F×F} {C : E→F×F} {D B h k : ℕ}

variable [Algebra RF F] [FiniteDimensional RF F]

variable {δ β:Type} [Fintype δ] [Fintype β] {y:δ→F} {b:β→F} {u:F×F}

theorem extend {n:ℕ} (f:fits y h u)
    (m:∀i,Form b 0 (y i)) (le:Fintype.card δ*h≤n) : fits b n u := by
  have l := f.1.transfer m
  have r := f.2.transfer m
  rw [zero_add] at l r
  exact ⟨l.mono le,r.mono le⟩

theorem glue (y:δ→F) (b:β→F) :
    ∃ w:Fin (Fintype.card δ+Fintype.card β)→F,(∀i,Form w 0 (y i)) ∧ (∀j,Form w 0 (b j)) := by
  obtain ⟨w,z⟩ := pad (Fintype.card_sum (α:=δ) (β:=β)).le (Sum.elim y b)
  exact ⟨w,fun i => z (.inl i),fun i => z (.inr i)⟩

theorem useOne {x:F} (q:height x≤B) : Form (fun _:Fin 1 => (1:F)) B x := by
  exact ⟨fun _=>x,fun _=>q,by simp⟩

theorem one_scale (n D h B:ℕ) :
    oneBudget n D (h*B) B = oneBudget n D h 1 * B := by
  unfold oneBudget rowBudget bill due
  ring

variable {f:α→ℕ→F×F} {g:E→ℕ→F×F}

def Known (V:Finset α) (A:Finset E) (f:α→ℕ→F×F) (g:E→ℕ→F×F) (k:ℕ)
    (y:δ→F) (h:ℕ) :=
    (∀i∈V,∀ j≤k,fits y h (f i j)) ∧ (∀e∈A,∀ j≤k,fits y h (g e j))

theorem Known.step {n m:ℕ} {v:Fin n→F} {w:Fin m→F} {r t:ℕ}
    (a:Known V A f g k v (r*B))
    (q:∀i∈V,fits w (t*B) (f i (k+1))) (c:∀e∈A,fits w (t*B) (g e (k+1))) :
    ∃ z:Fin (n+m)→F,Known V A f g (k+1) z ((n*r+m*t)*B) := by
  have q₀ := glue v w
  rw [Fintype.card_fin,Fintype.card_fin] at q₀
  obtain ⟨z,l,h⟩ := q₀
  have low : Fintype.card (Fin n) * (r*B)≤(n*r+m*t)*B := by
    rw [Fintype.card_fin,←Nat.mul_assoc,Nat.add_mul]
    omega
  have high : Fintype.card (Fin m) * (t*B)≤(n*r+m*t)*B := by
    rw [Fintype.card_fin,←Nat.mul_assoc,Nat.add_mul]
    omega
  refine ⟨z,?_,?_⟩
  · intro i hi j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | u
    · exact extend (q i hi) h high
    exact extend (a.1 i hi j (by omega)) l low
  intro e he j hj
  rcases Nat.eq_or_lt_of_le hj with rfl | u
  · exact extend (c e he) h high
  exact extend (a.2 e he j (by omega)) l low

end
end Erdos104.A2


namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101 CapVal101
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {α E : Type} {V : Finset α} {A : Finset E}
    {s : E→Finset α} {P : α→F×F} {C : E→F×F} {D B h k : ℕ}

def Scale (D k n r:ℕ) := ∀ {F α E:Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F] [DecidableEq α]
  {A:Finset E} {s:E→Finset α} {V:Finset α} {f:α→ℕ→F×F} {g:E→ℕ→F×F}
  {B:ℕ},Data V A s D → (∀e∈A,(s e).card=3) →
    Chassis A s V (fun i=>f i 0) (fun e=>g e 0) B →
    (∀e∈A,∀i∈s e,passes (k+1) (f i) (g e)) →
    ∀ z:F,0<height z → height z≤B →
    ∃ y:Fin n→F,Known V A f g k y (r*B)

theorem scale (D k:ℕ) : ∃ n r,Scale D k n r := by
  induction k with
  | zero =>
    refine ⟨1,1,?_⟩
    intro F α E _ _ _ _ _ _ A s V f g B _ _ chassis _ _ _ _
    rw [one_mul]
    refine ⟨fun _=>1,?_,?_⟩
    · intro i hi j hj
      rw [Nat.eq_zero_of_le_zero hj]
      exact ⟨useOne (chassis.points _ hi).1,useOne (chassis.points _ hi).2⟩
    intro e he j hj
    rw [Nat.eq_zero_of_le_zero hj]
    exact ⟨useOne (chassis.centers _ he).1,useOne (chassis.centers _ he).2⟩
  | succ k prev =>
    obtain ⟨n,r,old⟩ := prev
    let l := Fintype.card (Fin n × Fin n)
    let m := labels l D
    let t := oneBudget l D (k*(4*r)) 1
    refine ⟨n+m,n*r+m*t,?_⟩
    intro F α E _ _ _ _ _ _ A s V f g B data tri chassis conv z hz bz
    have c (e) (he:e∈A) (i) (hi:i∈s e) : passes (k+1) (f i) (g e) :=
      fun j hj => conv e he i hi j (by omega)
    obtain ⟨x,known⟩ := old data tri chassis c z hz bz
    have w (e) (he:e∈A) (i) (hi:i∈s e) := lower (conv e he i hi)
      (Nat.lt_succ_self _) (known.1 i (data.inc _ he hi)) (known.2 e he)
    obtain ⟨y,q,b⟩ := chassis.one data tri z hz bz
      (Q:=fun i=>f i (k+1)) (Z:=fun e=>g e (k+1)) w
    rw [show k*(4*(r*B))=k*(4*r)*B by ring,one_scale] at q b
    exact Known.step (w:=y) known q b

end
end Erdos104.A2
#print axioms Erdos104.A2.scale
