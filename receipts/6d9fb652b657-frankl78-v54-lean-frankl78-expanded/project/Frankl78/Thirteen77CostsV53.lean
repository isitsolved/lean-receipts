import Frankl78.MatchingPairV53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2300000

theorem thirteen_pent_column_v53 (R : Root F) (hn : (activeGround F).card=13)
    (hspan : R.k ≤ R.h+8) {C : Family α}
    (hs : ∀ T∈C,T∈F ∧ T.card=5) {M : ℕ} (h14 : 81≤M)
    (hhi : 4*C.card+5≤M) (hlo : 81+42*(crownPairsActualV24 F).card≤M)
    (A : Finset α) (hA : A∈F) :
    3*(∑ T∈C,pentCutV51 (actualCrownV23 F) T A) ≤ M*(A.card-5) := by
  let B := actualCrownV23 F
  have h11 : ∀ T, A∪T∈B → 11≤(A∪T).card := by
    intro T h
    have := crown_row_size_v30 R hspan h
    omega
  by_cases hl : A.card≤5
  · have he : (∑ T∈C,pentCutV51 B T A)=0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_le A T
      have hnot : A ∪ T ∉ B := fun h=>by have := h11 T h; omega
      simp [pentCutV51,hnot]
    rw [show (∑ T∈C,pentCutV51 (actualCrownV23 F) T A)=0 from he,mul_zero]
    omega
  have hp := thirteen_pair_count_v51 R hn hspan hs A hA
  by_cases h7 : A.card=6
  · rw [h7] at hp
    change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=11)).card ≤ 3 at hp
    have h : (∑ T∈C, pentCutV51 B T A) ≤
        ∑ T∈C, (if A∪T∈B ∧ (A∪T).card=11 then 9 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_le A T
      by_cases hm : A∪T∈B
      · have := h11 T hm
        simp only [pentCutV51,hm,show (A∪T).card=11 by omega, true_and, if_true]
        split_ifs <;> omega
      · simp [pentCutV51,hm]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    change 3*(∑ T∈C,pentCutV51 B T A) ≤ _
    rw [h7,show (6:ℕ)-5=1 from rfl]
    omega
  clear hp
  have hp := thirteen_pair_limit_v51 hn hs A
  by_cases h8 : A.card=7
  · rw [h8] at hp
    change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=11)).card ≤ (crownPairsActualV24 F).card * 7 at hp
    let D := activeGround F \ A
    have hd : D.card + A.card = 13 :=
      (Finset.card_sdiff_add_card_eq_card (crown_member_ground hA)).trans hn
    have hsub : C.filter (fun T=>Disjoint A T) ⊆ D.powersetCard 5 := by
      intro T ht
      obtain ⟨hm,hdis⟩ := Finset.mem_filter.mp ht
      obtain ⟨hf,h4⟩ := hs T hm
      exact Finset.mem_powersetCard.mpr ⟨fun _ h => Finset.mem_sdiff.mpr
        ⟨crown_member_ground hf h,fun ha=>Finset.disjoint_left.mp hdis ha h⟩,h4⟩
    have hcap := Finset.card_le_card hsub
    rw [Finset.card_powersetCard,show D.card=6 by omega] at hcap
    change _ ≤ 6 at hcap
    have h : (∑ T∈C, pentCutV51 B T A) ≤ ∑ T∈C,
        (9*(if Disjoint A T then 1 else 0) +
         4*(if A∪T∈B ∧ (A∪T).card=11 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_add_card_inter A T
      have he : Disjoint A T ↔ (A∩T).card=0 :=
        Finset.disjoint_iff_inter_eq_empty.trans Finset.card_eq_zero.symm
      by_cases hm : A∪T∈B
      · simp only [pentCutV51,hm,true_and,he]
        split_ifs <;> omega
      · simp [pentCutV51,hm]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_boole,
      Finset.sum_boole,Nat.cast_id,Nat.cast_id] at h
    change 3*(∑ T∈C,pentCutV51 B T A) ≤ _
    rw [h8,show (7:ℕ)-5=2 from rfl]
    omega
  have hi := sparse_cost_v51 (v:=pentCutV51) (B:=B) (w:=4) (K:=5) hs (fun _ _=>rfl) A hA (by omega)
  change _ ≤ 4*C.card+5 at hi
  rw [Nat.mul_comm M]
  exact Nat.mul_le_mul (by omega) (hi.trans hhi)

theorem thirteen_mixed_quad_v53 (R : Root F) (hn : (activeGround F).card=13)
    (hspan : R.k≤R.h+8) {C : Family α} (hs : ∀ T∈C,T∈F ∧ T.card=4)
    (M u : ℕ) (h14 : 14≤M) (hhi : 3*C.card+5≤4*M)
    (hlo : 40+24*(crownPairsActualV24 F).card≤3*M ∨ M=30)
    (hu : u≤((actualResidualV25 F).filter (fun A=>13≤A.card+4)).card) :
    let H := actualResidualV25 F
    let Q := ∑ A∈H,∑ T∈C,quadCutV51 (actualCrownV23 F) T A
    Q+(4*M-(3*C.card+5))*u≤M*(∑ A∈H,(A.card-5)) := by
  intro H Q
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) Q).trans
  let B := actualCrownV23 F
  have h : ∀ A∈H,(∑ T∈C,quadCutV51 B T A)+
      (4*M-(3*C.card+5))*(if 13≤A.card+4 then 1 else 0)≤M*(A.card-5) := by
    intro A ha
    have hA := (Finset.mem_sdiff.mp ha).1
    by_cases h9 : 13≤A.card+4
    · rw [if_pos h9,mul_one]
      have hi := sparse_cost_v51 (v:=quadCutV51) (B:=B) (w:=3) (K:=4) hs (fun _ _=>rfl) A hA (by omega)
      change _ ≤ 3*C.card+5 at hi
      have := Nat.mul_le_mul_left M (show 4≤A.card-5 by omega)
      omega
    rw [if_neg h9,mul_zero,add_zero]
    rcases hlo with h|h
    · exact sparse_quad_thirteen_v51 R hn hspan hs h14 hhi h A hA
    rw [h]
    exact thirteen_quad_column_v51 R hn hspan hs A hA
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,←Finset.mul_sum] at hh
  exact hh

#print axioms thirteen_pent_column_v53
#print axioms thirteen_mixed_quad_v53
end Frankl78
