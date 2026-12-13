import C4Gate104
import A2Lift104

/-! Adapter from the genuine two-direction A2 jets to four separate raw
directions. The two conjugates are formal solutions in their own right;
no linear combination of higher jets is used. -/
namespace Erdos104C4.Link
open Finset Erdos104.OrderDet Erdos104.A2 Local UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.T4.QE.Velocity UnitCircleNetwork.T4.QE.Packets
noncomputable section
open scoped Classical
variable {K F X Y Z α E : Type} [Field K] [Field F]
    {I : Type*} {S : Finset I} {v : I → LocalOrder K} {B D : ℝ}
    {sl : RealSlice F} {H : X → Y → Z → Prop} {k : ℕ}
    {V : Finset α} {A : Finset E} {s : E → Finset α} {w : K ≃+* K}
    {P : α → K × K} {C : E → K × K} {f : Duo α K} {g : Duo E K}

structure Seats (V : Finset α) (A : Finset E) (s : E → Finset α) (H : X → Y → Z → Prop) where
  p : X → α
  q : Y → α
  r : Z → α
  c : X → Y → Z → E
  vertP : ∀ x, p x ∈ V
  vertQ : ∀ y, q y ∈ V
  vertR : ∀ z, r z ∈ V
  edge : ∀ x y z, H x y z → c x y z ∈ A
  labels : ∀ x y z, H x y z → ∀ i, i ∈ s (c x y z) ↔ i=p x ∨ i=q y ∨ i=r z

structure Frame (V : Finset α) (A : Finset E) (s : E → Finset α)
    (P : α → K × K) (C : E → K × K) (f : Duo α K) (g : Duo E K)
    (k : ℕ) (w : K ≃+* K) : Prop where
  raw : Raw V A s P C f g k
  inv : ∀ x, w (w x) = x
  realP : ∀ i ∈ V, (P i).2 = w (P i).1
  realC : ∀ e ∈ A, (C e).2 = w (C e).1

def reflect (w : K ≃+* K) (x : K × K) : Pt K := (w x.2,w x.1)
abbrev side (j : Fin 4) : Fin 2 := ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
def stream (w : K ≃+* K) (f : Duo α K) (i : α) (j : Fin 4) (m : ℕ) :=
  if j.val < 2 then f (side j) i m else reflect w (f (side j) i m)
def tube (w : K ≃+* K) (f : Duo α K) (i : α) : Tower K where
  pos := f 0 i 0
  t j m := if m=0 then f 0 i 0 else stream w f i j m
  start _ := if_pos rfl

theorem tube_eq (inv : ∀ x, w (w x) = x) {i : α} {p : K×K}
    (a : ∀ j, f j i 0 = p) (b : p.2 = w p.1) (j : Fin 4) :
    (tube w f i).t j = stream w f i j := by
  funext m
  by_cases h : m=0
  · subst m
    simp [tube,stream,a,reflect,b,inv]
    intro _
    exact Prod.ext rfl b
  exact if_neg h

theorem mirrored {p c : ℕ → K×K} (w : K ≃+* K)
    (ok : Erdos104.A2.passes k p c) :
    Erdos104C3.Convolution k (fun m => reflect w (p m)) (fun m => reflect w (c m)) := by
  intro i hi
  let f (m : ℕ) := ((p m).1-(c m).1)*((p (i-m)).2-(c (i-m)).2)
  have e : ∑ m ∈ range (i+1), f (i-m) = ∑ m ∈ range (i+1), f m := by
    simpa using Finset.sum_range_reflect f (i+1)
  have r : w (∑ m ∈ range (i+1), f m) = if i=0 then 1 else 0 := by
    dsimp only [f]
    rw [ok i hi]
    split <;> simp
  rw [←r,←e,map_sum]
  apply sum_congr rfl
  intro m hm
  simp only [reflect,f,Nat.sub_sub_self (show m ≤ i by simpa using mem_range.mp hm),map_mul,map_sub]
  exact mul_comm _ _

variable (d : Frame V A s P C f g k w) (l : Seats V A s H)

include d in
theorem conv (i : α) (e : E) (hi : i∈V) (he : e∈A) (ie : i∈s e) :
    Local.passes k (tube w f i) (tube w g e) := by
  intro j
  rw [tube_eq d.inv (fun t => d.raw.vert t i hi) (d.realP i hi),
    tube_eq d.inv (fun t => d.raw.edge t e he) (d.realC e he)]
  unfold stream
  have z := d.raw.conv (side j) e he i ie
  by_cases hj : j.val < 2
  · simp only [if_pos hj]; exact z
  simp only [if_neg hj]; exact mirrored w z

def linked (d : Frame V A s P C f g k w) (l : Seats V A s H) : Fieldwork k H K where
  p x := tube w f (l.p x)
  q y := tube w f (l.q y)
  r z := tube w f (l.r z)
  c x y z := tube w g (l.c x y z)
  left x y z h := conv d _ _ (l.vertP x) (l.edge x y z h)
    ((l.labels x y z h _).mpr (.inl rfl))
  mid x y z h := conv d _ _ (l.vertQ y) (l.edge x y z h)
    ((l.labels x y z h _).mpr (.inr (.inl rfl)))
  right x y z h := conv d _ _ (l.vertR z) (l.edge x y z h)
    ((l.labels x y z h _).mpr (.inr (.inr rfl)))

end
end Erdos104C4.Link
#print axioms Erdos104C4.Link.linked
