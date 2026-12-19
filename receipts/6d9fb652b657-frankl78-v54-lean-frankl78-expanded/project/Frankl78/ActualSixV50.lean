import Frankl78.ActualWeightV50
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 1500000

/-- A six-set that exits the residual by union with a triple
determines a missing pair on the five complementary points. The pairs
are a matching, and each determines the whole triple. -/
theorem actual_charge_six_v50 (R : Root F) (hn : (activeGround F).card=11)
    (hspan : R.k ≤ R.h+8) {C : Family α} (hs : C ⊆ crownTriplesV22 F)
    (A : Finset α) (hA : A∈F) (ha : A.card=6) :
    (∑ T∈C,actualChargeV50 F T A) ≤ 8 := by
  let D := activeGround F \ A
  let K := (crownPairsActualV24 F).filter (fun B => B ⊆ D)
  let H := C.filter (fun T => A ∪ T ∈ actualCrownV23 F)
  have hD : D.card=5 := by
    have h : D.card + A.card = (activeGround F).card :=
      Finset.card_sdiff_add_card_eq_card (crown_member_ground hA)
    omega
  have hK : K.card≤2 := by
    have h := crown_matching_inside_v22 (D:=D) (root_crown_pairs_actual_v24 R hspan) (le_refl _)
    rw [hD] at h
    exact h.trans (min_le_right _ _)
  have hsub : H ⊆ K.image (fun B => D \ B) := by
    intro T ht
    obtain ⟨htC,hmem⟩ := Finset.mem_filter.mp ht
    have ht3 := (Finset.mem_filter.mp (hs htC)).2
    have h9 := Finset.card_union_le A T
    rcases Finset.mem_insert.mp hmem with eq|hi
    · rw [eq] at h9
      omega
    obtain ⟨v,hv,hvAT⟩ := Finset.mem_image.mp hi
    let B := missingV23 F v
    have hb : B ⊆ activeGround F := missing_subset_ground_v23 hv
    have hEq : activeGround F \ B = A ∪ T := hvAT
    have hh := Finset.card_sdiff_add_card_eq_card hb
    rw [hEq] at hh
    have h2 : B.card=2 := by
      have hle : B.card≤2 := (root_missing_rank_v23 R hspan v).2
      omega
    have hdis := Finset.card_union_add_card_inter A T
    have hem : A ∩ T = ∅ := Finset.card_eq_zero.mp (by omega)
    have hBD : B ⊆ D := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hb hx,fun hxa=>?_⟩
      have h : x∈activeGround F \ B := hEq.symm ▸ Finset.mem_union_left T hxa
      exact (Finset.mem_sdiff.mp h).2 hx
    have hbk : B∈K := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨v,Finset.mem_filter.mpr ⟨hv,h2⟩,rfl⟩,hBD⟩
    refine Finset.mem_image.mpr ⟨B,hbk,?_⟩
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have h : x∈activeGround F \ B := by rw [hEq]; exact Finset.mem_union_right A hx
      obtain ⟨hxU,hxB⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxU,fun hxA =>
        Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hem) hxA hx⟩,hxB⟩
    have := Finset.card_sdiff_add_card_eq_card hBD
    omega
  have hH : H.card ≤ 2 := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hK)
  have h : (∑ T∈C, actualChargeV50 F T A) ≤
      ∑ T∈C, (if A∪T∈actualCrownV23 F then 4 else 0 : ℕ) := by
    apply Finset.sum_le_sum
    intro T _
    unfold actualChargeV50
    split_ifs <;> omega
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at h
  change _ ≤ H.card*4 at h
  omega
#print axioms actual_charge_six_v50
end Frankl78
