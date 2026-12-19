import Frankl78.TwelveNumericV51
import Frankl78.TwelveTripleV51
import Frankl78.TwelveQuadV51

/-! Twelve points in the nonordinary matching regime at 67 and 69 members.
The loss of at least five incidences allows the actual crown to lose one
incidence, while retaining the four-unit saving needed for the residual. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2000000

theorem twelve_quad_tangent_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hk : 33≤R.k) (hk' : R.k≤34) (hspan : R.k≤R.h+8)
    {C : Family α} (hs : ∀ T∈C,T∈F ∧ T.card=4) (i : ℕ) :
    let G := (F.erase ∅) \ actualCrownV23 F
    let a := (crownTriplesV22 G).card
    8*C.card + (2*i+1)*4*C.card ≤
      4*a*C.card+12*(i*(i+1))+41*(∑ A∈G,(A.card-5)) := by
  let G := (F.erase ∅) \ actualCrownV23 F
  let H := actualResidualV25 F
  have h9 : ∀ A∈actualCrownV23 F, 9≤A.card := by
    intro A hA
    have := crown_row_size_v30 R hspan hA
    omega
  have hf : ∀ x∈activeGround F, freq H x ≤ R.k-12 := by
    intro x hx
    have := root_residual_column_cap_v25 R hspan hx
    unfold H
    omega
  have hw := quad_weight_sum_v51 R h9
    (fun _ ha _ hd he=>actual_crown_upward_v50 R hspan ha hd he) hs hf i
  have he : G=H.erase ∅ := by
    ext A
    simp [G,H,actualResidualV25,and_assoc,and_left_comm,and_comm]
  have ht : crownTriplesV22 H=crownTriplesV22 G := by
    rw [he]
    ext T
    by_cases h : T=∅ <;> simp [crownTriplesV22,h]
  have heq : (∑ A∈H,(A.card-5)) = ∑ A∈G,(A.card-5) := by
    rw [he]
    by_cases h0 : (∅ : Finset α)∈H
    · simpa using (Finset.sum_erase_add _ (fun A : Finset α=>A.card-5) h0).symm
    · rw [Finset.erase_eq_of_not_mem h0]
  have hq : (∑ A∈H,∑ T∈C,quadCutV51 (actualCrownV23 F) T A) ≤
      41*(∑ A∈G,(A.card-5)) := by
    rw [←heq,Finset.mul_sum]
    exact Finset.sum_le_sum fun A ha=>twelve_quad_column_v51 R hn hspan hs A
      (Finset.mem_sdiff.mp ha).1
  have hc := actual_residual_card_v25 R
  have hsize := R.size
  have hl : (8+20*(R.k-12))*C.card ≤ 8*H.card*C.card :=
    Nat.mul_le_mul_right _ (by unfold H; omega)
  change 8*H.card*C.card+(2*i+1)*4*C.card ≤
    (20*(R.k-12)+4*(crownTriplesV22 H).card)*C.card+_+_ at hw
  rw [ht,hn,Nat.add_mul (20*(R.k-12))] at hw
  rw [Nat.add_mul] at hl
  dsimp only [H,actualResidualV25] at hw hq hl
  dsimp only [G] at hw hq ⊢
  omega

theorem root_twelve_matching_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hk : 33≤R.k) (hk' : R.k≤34) (hspan : R.k≤R.h+8) (h5 : R.h+5≤R.k) : False := by
  let B := actualCrownV23 F
  let G := (F.erase ∅) \ B
  let C := G.filter (fun A=>A.card=4)
  have h9 : ∀ A∈B, 9≤A.card := by
    intro A hA
    have := crown_row_size_v30 R hspan hA
    omega
  have hb : B ⊆ F.erase ∅ := by
    intro A hA
    refine Finset.mem_erase.mpr ⟨?_,root_actual_crown_subset_v23 R hA⟩
    exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by have := h9 A hA; omega))
  have hcard : B.card = 13 := by rw [show B.card=_ from root_actual_crown_card_v23 R,hn]
  obtain ⟨hs,he,hle,ht⟩ := cut_triple_v49 R B hb
  have hz : (∑ A∈B,highFeeV49 A)=0 := by
    apply Finset.sum_eq_zero
    intro A ha
    have := h9 A ha
    unfold highFeeV49
    split <;> omega
  rw [hz,add_zero] at ht
  have hi := min_loss_v50 R
  have hm := matching_loss_v50 R hspan
  rw [hn] at hi hm
  change 5*12^2 + crownRankSum F ≤ 12*R.k+5*crownRankSum B at hm
  have hd : (∑ A∈G,(A.card-5)) =
      (∑ A∈G,(A.card-4))-(G.filter (fun A=>5≤A.card)).card := by
    have hh : (∑ A∈G, ((A.card-5) + (if 5≤A.card then 1 else 0))) =
        ∑ A∈G,(A.card-4) := by
      apply Finset.sum_congr rfl
      intro A _
      split <;> omega
    rw [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at hh
    omega
  have hcap : (∑ A∈G,(A.card-4)) ≤ 6*(G.filter (fun A=>5≤A.card)).card := by
    have hv : (∑ A∈G,(A.card-4)) ≤ ∑ A∈G, 6*(if 5≤A.card then 1 else 0) := by
      apply Finset.sum_le_sum
      intro A ha
      obtain ⟨hf,hb'⟩ := Finset.mem_sdiff.mp ha
      have hm' := actual_residual_rank_v50 R (A:=A)
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hf).2,hb'⟩)
      split <;> omega
    rw [← Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at hv
    exact hv
  have hC : ∀ T∈C,T∈F ∧ T.card=4 := by
    intro T ht'
    obtain ⟨hmem,h4⟩ := Finset.mem_filter.mp ht'
    exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem).1).2,h4⟩
  have hc := actual_double_count_twelve_v51 R hn hk hk' hspan
  change 78*(crownTriplesV22 G).card ≤
    max 12 ((crownTriplesV22 G).card+6)*(∑ A∈G,(A.card-5)) at hc
  rw [hd] at hc
  refine twelve_numeric_v51 _ _ _ _ (by omega) (by omega) hle hcap ht hc ?_
  intro i
  have hq := twelve_quad_tangent_v51 R hn hk hk' hspan hC i
  change 8*C.card+(2*i+1)*4*C.card≤
    4*(crownTriplesV22 G).card*C.card+12*(i*(i+1))+41*(∑ A∈G,(A.card-5)) at hq
  rw [hd] at hq
  exact hq

#print axioms root_twelve_matching_v51
end Frankl78
