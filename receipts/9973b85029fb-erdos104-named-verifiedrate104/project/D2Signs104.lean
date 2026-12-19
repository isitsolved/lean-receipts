import D2Panel104
import SignedActive104
import Mathlib.Data.Int.Interval

/-! Transfer both signs of the valuation partition to a positive C4 mesh.
All signed sites are admitted, and the bound applies on any subfamily.
Half-cell and quarter-cell thresholds are not integers. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Local
abbrev Site (P : Type) := (_:P) × ℤ

def offset (t : ℤ) : ℝ := (t:ℝ)+1/2

theorem offset_ne (t : ℤ) : offset t ≠ 0 := by
  intro e
  have a : 2*t+1=0 := by
    exact_mod_cast (show 2*(t:ℝ)+1=0 by unfold offset at e;linarith)
  omega

theorem discrete_width {P : Type} (L : Finset (Site P)) (p : P)
    (r : ℝ) (hr : 0≤r) :
    mass L (fun _ => 1/4) (fun i => i.1=p ∧ |offset i.2|≤r) ≤ r := by
  let u : ℕ := ⌊2*r⌋₊
  let W := L.filter (fun i => i.1=p ∧ |offset i.2|≤r)
  have le : W.card ≤ (Icc (-(u:ℤ)) ((u:ℤ)-1)).card := by
    refine card_le_card_of_injOn (fun i => i.2) ?_ ?_
    · rintro ⟨t,j⟩ hj
      have b : |offset j| ≤ r := (mem_filter.mp hj).2.2
      have a : |2*j+1| ≤ (u:ℤ) := by
        have v : ((2*j+1).natAbs:ℝ) ≤ 2*r := by
          rw [Nat.cast_natAbs,Int.cast_abs]
          push_cast
          rw [show 2*(j:ℝ)+1=2*offset j by unfold offset;ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
          exact mul_le_mul_of_nonneg_left b (by norm_num)
        have e : (2*j+1).natAbs ≤ u := Nat.le_floor v
        simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr e)
      change j ∈ Icc _ _
      rw [mem_Icc]
      obtain ⟨h₁, h₂⟩ := abs_le.mp a
      omega
    rintro ⟨q,j⟩ hj ⟨w,k⟩ hk e
    have a : q=p := (mem_filter.mp hj).2.1
    have b : w=p := (mem_filter.mp hk).2.1
    change j=k at e
    subst q w k
    rfl
  rw [Int.card_Icc] at le
  have n : W.card ≤ 2*u := by omega
  have e : (W.card:ℝ) ≤ 2*(u:ℝ) := by exact_mod_cast n
  have m : (u:ℝ) ≤ 2*r := Nat.floor_le (by positivity)
  have count (A : Site P → Prop) : mass L (fun _ => 1/4) A = ((L.filter A).card : ℝ) * (1/4) := by
    rw [mass, ←sum_filter, sum_const, nsmul_eq_mul]
  rw [count]
  have eq : (@Finset.filter _ (fun i : Site P => i.1=p ∧ |offset i.2|≤r)
      (fun i => Classical.propDecidable _) L) = W := by
    ext i
    simp [W]
  rw [eq]
  linarith

def signedMesh {P : Type} (L : Finset (Site P)) : Mesh (Site P) P where
  L := L
  w _ := 1/4
  π i := i.1
  h i := |offset i.2|
  nonneg _ _ := by norm_num
  pos i _ := abs_pos.mpr (offset_ne _)
  width := discrete_width L

theorem axis_regular (n t : ℤ) (s : ℝ)
    (hs : s=offset t ∨ s=offset t/2) (m : ℤ) : (n:ℝ)+s ≠ m := by
  intro e
  rcases hs with rfl|rfl
  · have a : 2*(m-n)=2*t+1 := by
      exact_mod_cast (show 2*((m:ℝ)-n)=2*t+1 by unfold offset at e;linarith)
    omega
  have a : 4*(m-n)=2*t+1 := by
    exact_mod_cast (show 4*((m:ℝ)-n)=2*t+1 by unfold offset at e;linarith)
  omega

variable {k h e : ℕ}
    (d : Erdos104.Anchor.Frame V A s U O k h γ)
    (L : Finset d.Site)

def polarity (axis : Bool) (z : ℝ) := if axis then -z else z

def sideGauge (axis : Bool) := sign d (signedMesh L)
  (fun p => polarity axis (centerShift d p))

def thin (e : ℕ) (L : Finset d.Site) :=
  ∀ i∈L, ∀ x∈V,
    e^2*(V.filter (fun y => d.active i x y)).card ≤ V.card ∧
    e^2*(V.filter (fun y => d.activeAt i.1 (offset i.2/2) x y)).card ≤ V.card

theorem orient [DecidableEq α] (D : Erdos104.A0.Design A s V γ)
    (i : d.Site) (axis : Bool) {r z : ℝ}
    (hz : z=offset i.2 ∨ z=offset i.2/2)
    (hr : r = -polarity axis z) (x y : α) :
    cluster (sideGauge d L axis) axis i r (d.p x) (d.p y) ↔
      d.activeAt i.1 z x y := by
  have ne := axis_regular (d.m i.1) i.2 z hz
  have nn (j : ℤ) : -((d.m i.1:ℝ)+z)≠j := by
    intro c
    exact ne (-j) (by rw [Int.cast_neg];linarith)
  have a₀ : a (sideGauge d L axis) i=polarity axis (d.m i.1:ℝ) := by
    change polarity axis (centerShift d i.1) = _
    rw [d.center_shift D]
  have reg : Regular (sideGauge d L axis) i r := by
    unfold Regular
    rw [a₀,hr]
    cases axis
    · simp only [polarity,Bool.false_eq_true,↓reduceIte,sub_neg_eq_add,←neg_add]
      exact ⟨ne,nn⟩
    simp only [polarity,↓reduceIte,neg_neg,sub_eq_add_neg,←neg_add]
    exact ⟨nn,ne⟩
  rw [cluster_strict reg,a₀,hr]
  cases axis
  · simp only [polarity,Bool.false_eq_true,↓reduceIte,sub_neg_eq_add,←neg_add]
    rfl
  simp only [polarity,↓reduceIte,neg_neg,sub_eq_add_neg,←neg_add]
  rw [← sub_eq_add_neg, ← sub_eq_add_neg]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem cluster_pair {K P I : Type} [Field K] {u : Gauge I P K} {i : I}
    {axis : Bool} {r : ℝ} {x y z : Pt K}
    (a₁ : cluster u axis i r z x) (a₂ : cluster u axis i r z y) :
    cluster u axis i r x y := by
  have b := a₁.rev
  constructor
  · simpa only [sub_add_sub_cancel] using (loc u i).filter.add b.1 a₂.1
  simpa only [sub_add_sub_cancel] using (loc u i).filter.add b.2 a₂.2

theorem fee_move [DecidableEq α] (D : Erdos104.A0.Design A s V γ)
    (i : d.Site) (axis : Bool) {r z : ℝ}
    (hz : z=offset i.2 ∨ z=offset i.2/2)
    (hr : r = -polarity axis z)
    (limit : ∀ x∈V, e^2*(V.filter (fun y => d.activeAt i.1 z x y)).card ≤ V.card)
    {R : Type} (w : R→α) (inj : Function.Injective w) (here : ∀ u,w u∈V)
    (W : Finset R) :
    Few (sideGauge d L axis) axis i r e V.card W (fun x => d.p (w x)) := by
  intro c
  let G := sideGauge d L axis
  let B := W.filter (fun x => cluster G axis i r c (d.p (w x)))
  change e^2 * B.card ≤ V.card
  rcases B.eq_empty_or_nonempty with f|⟨x,hx⟩
  · rw [f,card_empty,Nat.mul_zero];exact Nat.zero_le _
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn w ?_ inj.injOn))
    (limit (w x) (here _))
  intro y hy
  exact mem_filter.mpr ⟨here y,(orient d L D i axis hz hr (w x) (w y)).mp
    (cluster_pair (mem_filter.mp hx).2 (mem_filter.mp hy).2)⟩

end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.discrete_width
#print axioms Erdos104C4.Bridge.fee_move
