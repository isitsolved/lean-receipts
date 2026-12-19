import Frankl78.TwelveDoubleV51
import Frankl78.TwelveEndNumericV51
import Frankl78.TwelveOneV51
import Frankl78.TwelvePentV51

/-! Exclusion of every normalized twelve-point root whose span is at most
eight. With two omitted pairs the double intersection estimate suffices.
For the last cases the stronger triple and five-set bounds are combined. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2800000

theorem root_twelve_all_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hspan : R.k≤R.h+8) : False := by
  by_cases hcases : R.k≤35 ∨ 2≤(crownPairsActualV24 F).card
  · exact root_twelve_double_v51 R hn hspan hcases
  have hone : (crownPairsActualV24 F).card≤1 := by omega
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
  have hi := root_residual_sum_budget_v25 R hspan (fun _ => 0)
    (fun _ hx => by simpa using root_residual_column_cap_v25 R hspan hx)
  have hsum : crownRankSum (actualResidualV25 F)+crownRankSum B=crownRankSum F :=
    Finset.sum_sdiff (f:=Finset.card) (root_actual_crown_subset_v23 R)
  rw [hn] at hi
  have hk := root_k_ge_32_v50 R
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
  let L := crownTriplesV22 G
  have hL : L ⊆ crownTriplesV22 F := by
    intro T ht'
    obtain ⟨hmem,h3⟩ := Finset.mem_filter.mp ht'
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem).1).2,h3⟩
  have hkb := R.kBound
  apply twelve_pent_v51 R hn hspan
  unfold B at hs he hcard hsum
  refine twelve_end_numeric_v51 R.k _ _ _ _ _ R.kBound (by omega) hone
    (by omega) (by omega) hle hcap ht ?_ ?_ ?_ ?_
  · intro i
    have htr := matching_triple_tangent_v51 R (by omega) (by omega) hspan hL
      (L:=31) (by omega) (twelve_one_triple_v51 R hn hone hspan hL) i
    rw [hn,matching_excess_eq_v51] at htr
    exact htr
  · intro i
    have hq := matching_quad_tangent_v51 R (by omega) (by omega) hspan hC
      (L:=0) (J:=12) (by omega) (twelve_one_quad_v51 R hn hone hspan hC) i
    rw [hn,matching_excess_eq_v51] at hq
    exact hq
  · intro h0 i
    have hcut := twelve_full_cut_v51 R hn hspan h0
    have ht4 : ∀ A∈F, 4*(∑ T∈L,actualChargeV50 F T A) ≤ max 11 (L.card+3)*(A.card-5) := by
      intro A hA
      have hpay := charge_column_v50 R hL A hA hn (by omega) (L:=max 11 (L.card+3))
        (by omega) (by omega)
      apply le_trans _ hpay
      apply Nat.mul_le_mul_left
      apply Finset.sum_le_sum
      intro T _
      by_cases hm : A∪T∈actualCrownV23 F
      · have hh := hcut _ hm
        simp [actualChargeV50,chargeV50,hm,show 12≤(A∪T).card+1 by omega]
      · simp [actualChargeV50,hm]
    have htr := matching_triple_tangent_v51 R (by omega) (by omega) hspan hL
      (L:=31) (by omega) ht4 i
    rw [hn,matching_excess_eq_v51] at htr
    exact htr
  · intro h0
    have hv := twelve_shared_total_v51 R hn hspan (twelve_full_cut_v51 R hn hspan h0) hL
    rw [matching_excess_eq_v51] at hv
    exact hv

#print axioms root_twelve_all_v51
end Frankl78
