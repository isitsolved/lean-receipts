import D2Signs104

/-! The genuine three-label record is charged at only one of the two
orientations; Fee_move does not assume all cluster centers are labels. -/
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

def hits (H : X → Y → Z → Prop) (P : X → Y → Z → Prop) :=
  ∑ x∈univ, ∑ a∈FourEdge.edges H x univ univ, if P x a.1 a.2 then (1:ℝ) else 0

theorem hits_eq (P : X → Y → Z → Prop) :
    hits H P = ∑ x∈univ, ∑ y∈univ, ∑ z∈univ, if H x y z ∧ P x y z then (1:ℝ) else 0 := by
  unfold hits FourEdge.edges
  simp only [sum_filter,sum_product,ite_and]

theorem hits_rotate (P : X → Y → Z → Prop) :
    hits H P = hits (rotH H) (rotH P) := by
  rw [hits_eq,hits_eq,sum_comm]
  apply sum_congr rfl
  intro _ _
  rw [sum_comm]
  rfl

def hitsSum (H : X → Y → Z → Prop) (L : Finset I) (P : I → X → Y → Z → Prop) :=
  ∑ i∈L, hits H (P i)

theorem flatten (L : Finset I) (P : I → X → Y → Z → Prop) :
    hitsSum H L P =
      ∑ x∈univ,∑ y∈univ,∑ z∈univ,
        ∑ i∈L, if H x y z ∧ P i x y z then (1:ℝ) else 0 := by
  simp only [hitsSum,hits_eq]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

variable {k h e : ℕ}
    (d : Erdos104.Anchor.Frame V A s U O k h γ)
    (l : Seats V A s H) (L : Finset d.Site)

def laneHit (i : d.Site) (_ : X) (y : Y) (z : Z) :=
  d.active i (l.q y) (l.r z)

def flagged (e : ℕ) (axis : Bool) :=
  marked (sideGauge d L axis) axis e V.card (data d l) univ univ univ

theorem selected [DecidableEq α] (sep : Separate l)
    (D : Erdos104.A0.Design A s V γ) (thinL : thin d e L)
    (axis : Bool) {i : d.Site} (hi : i∈L) (ax : |offset i.2|= -polarity axis (offset i.2))
    {x : X} {y : Y} {z : Z} (yes : H x y z ∧ laneHit d l i x y z) :
    flagged d l L e axis i x y z := by
  have mid : |offset i.2|/2= -polarity axis (offset i.2/2) := by
    rw [ax]
    cases axis <;> simp [polarity,neg_div]
  have plain {R : Type} (w : R → α) (inj : Function.Injective w)
      (here : ∀ r,w r∈V) (W : Finset R) :=
    fee_move d L D i axis (Or.inl rfl) ax (e:=e) (fun x hx => (thinL i hi x hx).1) w inj here W
  have half {R : Type} (w : R → α) (inj : Function.Injective w)
      (here : ∀ r,w r∈V) (W : Finset R) :=
    fee_move d L D i axis (Or.inr rfl) mid (e:=e) (fun x hx => (thinL i hi x hx).2) w inj here W
  have q : (fun y => ((data d l).q y).pos) = (fun y => d.p (l.q y)) :=
    funext fun y => d.raw.vert 0 _ (l.vertQ y)
  have r : (fun z => ((data d l).r z).pos) = (fun z => d.p (l.r z)) :=
    funext fun z => d.raw.vert 0 _ (l.vertR z)
  have a : (fun x => ((data d l).p x).pos) = (fun x => d.p (l.p x)) :=
    funext fun x => d.raw.vert 0 _ (l.vertP x)
  refine ⟨yes.1,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [q];exact plain l.q sep.q l.vertQ _
  · rw [r];exact plain l.r sep.r l.vertR _
  · rw [a];exact half l.p sep.p l.vertP _
  · rw [q];exact half l.q sep.q l.vertQ _
  · rw [r];exact half l.r sep.r l.vertR _
  rw [show ((data d l).q y).pos=d.p (l.q y) from congrFun q y,
    show ((data d l).r z).pos=d.p (l.r z) from congrFun r z]
  exact (orient d L D i axis (Or.inl rfl) ax _ _).mpr yes.2

theorem signed_major [DecidableEq α] (sep : Separate l)
    (D : Erdos104.A0.Design A s V γ) (thinL : thin d e L) :
    hitsSum H L (laneHit d l) ≤
      4 * (bill L (fun _ => 1/4) univ univ univ (flagged d l L e false) +
        bill L (fun _ => 1/4) univ univ univ (flagged d l L e true)) := by
  rw [flatten]
  unfold bill mass
  simp only [←sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ =>
    sum_le_sum fun i hi => ?_
  by_cases hit : H x y z ∧ laneHit d l i x y z
  · rw [if_pos hit]
    rcases le_total (offset i.2) 0 with h | h
    · have u := selected d l L sep D thinL false hi (abs_of_nonpos h) hit
      rw [if_pos u]
      split <;> norm_num
    have u := selected d l L sep D thinL true hi
      (show |offset i.2|= -polarity true (offset i.2) by simp [polarity,abs_of_nonneg h]) hit
    rw [if_pos u]
    split <;> norm_num
  rw [if_neg hit]
  split_ifs <;> norm_num

theorem paidAxis {ε : ℝ} {m t : ℕ} {J : Realization ℂ H}
    (h : Negligible d l (signedMesh L) J V.card e m t ε) (axis : Bool) :
    bill L (fun _ => 1/4) univ univ univ (flagged d l L e axis) ≤
      ε*(V.card:ℝ)^2*d.S := by
  have ok : (∑ u ∈ domain d (signedMesh L), |polarity axis (centerShift d u)|) ≤ d.S := by
    cases axis <;> simpa only [polarity, Bool.false_eq_true, ↓reduceIte,abs_neg] using
      centerShift_fee d (domain d (signedMesh L))
  exact h.1 _ ok univ univ univ axis

theorem pay_hit [DecidableEq α] {ε : ℝ} {m t : ℕ} {J : Realization ℂ H}
    (sep : Separate l) (D : Erdos104.A0.Design A s V γ) (thinL : thin d e L)
    (pay : Negligible d l (signedMesh L) J V.card e m t (ε/8)) :
    hitsSum H L (laneHit d l) ≤ ε*(V.card:ℝ)^2*d.S := by
  refine (signed_major d l L sep D thinL).trans ?_
  have x := paidAxis d l L pay false
  have y := paidAxis d l L pay true
  linarith only [x,y]

end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.pay_hit
