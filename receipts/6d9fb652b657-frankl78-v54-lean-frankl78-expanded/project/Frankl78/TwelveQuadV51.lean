import Frankl78.TwelvePairV51

/-! For a six-set, each quad which reaches the actual crown must omit one
of at most three matching pairs. For a seven-set there are at most five
disjoint quads and at most fourteen more which meet it once. Starting at
rank eight, the ordinary twelve-point column estimate applies. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 1900000

theorem twelve_quad_column_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hspan : R.k ≤ R.h+8) {C : Family α}
    (hs : ∀ T∈C,T∈F ∧ T.card=4) (A : Finset α) (hA : A∈F) :
    (∑ T∈C,quadCutV51 (actualCrownV23 F) T A) ≤ 41*(A.card-5) := by
  let B := actualCrownV23 F
  have h10 : ∀ T, A∪T∈B → 10≤(A∪T).card := by
    intro T h
    have := crown_row_size_v30 R hspan h
    omega
  by_cases hl : A.card≤5
  · have he : (∑ T∈C,quadCutV51 B T A)=0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_le A T
      have hnot : A ∪ T ∉ B := fun h=>by have := h10 T h; omega
      simp [quadCutV51,hnot]
    exact he.le.trans (Nat.zero_le _)
  have hp := twelve_pair_count_v51 R hn hspan hs A hA
  by_cases h6 : A.card=6
  · rw [h6] at hp
    change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=10)).card ≤ 3 at hp
    have h : (∑ T∈C, quadCutV51 B T A) ≤
        ∑ T∈C, (if A∪T∈B ∧ (A∪T).card=10 then 8 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_le A T
      by_cases hm : A∪T∈B
      · have := h10 T hm
        simp only [quadCutV51,hm,show (A∪T).card=10 by omega, true_and, if_true]
        split_ifs <;> omega
      · simp [quadCutV51,hm]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    change (∑ T∈C,quadCutV51 B T A) ≤ _
    omega
  by_cases h7 : A.card=7
  · rw [h7] at hp
    change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=10)).card ≤ 14 at hp
    let D := activeGround F \ A
    have hd : D.card + A.card = 12 :=
      (Finset.card_sdiff_add_card_eq_card (crown_member_ground hA)).trans hn
    have hsub : C.filter (fun T=>Disjoint A T) ⊆ D.powersetCard 4 := by
      intro T ht
      obtain ⟨hm,hdis⟩ := Finset.mem_filter.mp ht
      obtain ⟨hf,h4⟩ := hs T hm
      exact Finset.mem_powersetCard.mpr ⟨fun _ h => Finset.mem_sdiff.mpr
        ⟨crown_member_ground hf h,fun ha=>Finset.disjoint_left.mp hdis ha h⟩,h4⟩
    have hcap := Finset.card_le_card hsub
    rw [Finset.card_powersetCard,show D.card=5 by omega] at hcap
    change _ ≤ 5 at hcap
    have h : (∑ T∈C, quadCutV51 B T A) ≤ ∑ T∈C,
        (8*(if Disjoint A T then 1 else 0) +
         3*(if A∪T∈B ∧ (A∪T).card=10 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_add_card_inter A T
      have he : Disjoint A T ↔ (A∩T).card=0 :=
        Finset.disjoint_iff_inter_eq_empty.trans Finset.card_eq_zero.symm
      by_cases hm : A∪T∈B
      · simp only [quadCutV51,hm,true_and,he]
        split_ifs <;> omega
      · simp [quadCutV51,hm]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_boole,
      Finset.sum_boole,Nat.cast_id,Nat.cast_id] at h
    change (∑ T∈C,quadCutV51 B T A) ≤ _
    omega
  have h : (∑ T∈C,quadCutV51 B T A) ≤ ∑ T∈C, quadExactV50 T A := by
    apply Finset.sum_le_sum
    intro T ht
    have h4 := (hs T ht).2
    have hu := Finset.card_union_add_card_inter A T
    have he : Disjoint A T ↔ (A∩T).card=0 :=
      Finset.disjoint_iff_inter_eq_empty.trans Finset.card_eq_zero.symm
    simp only [quadCutV51,quadExactV50,he]
    by_cases hm : A∪T∈B
    · simp only [hm,true_and]
      split_ifs <;> omega
    · simp [hm]
  have hh := quad_exact_column_v50 hs A hA hn
  change (∑ T∈C,quadCutV51 B T A) ≤ _
  omega

#print axioms twelve_quad_column_v51
end Frankl78
