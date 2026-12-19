import Frankl78.ElevenTrimV51
import Frankl78.ElevenTangentV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3500000

theorem trim_pair_v53 {C : Family α} (hs : ∀ T∈C,T∈F ∧ T.card=4) (A : Finset α) :
    (C.filter (fun T=>A∪T∈elevenTrimCrownV51 F ∧ (A∪T).card=9)).card ≤
      (elevenNineRowsV51 F).card * A.card.choose (A.card+4-9) := by
  rw [←Finset.card_powersetCard,←Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun T=>(A∪T,T∩A))
  · intro T ht
    obtain ⟨hT,hU,h9⟩ := Finset.mem_filter.mp ht
    have h4 := (hs T hT).2
    have hc := Finset.card_union_add_card_inter A T
    rw [Finset.inter_comm] at hc
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hU).1,h9⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,by change (T∩A).card=A.card+4-9;omega⟩⟩
  intro T ht W hw h
  have h1 : A∪T=A∪W := congrArg Prod.fst h
  have h2 : T∩A=W∩A := congrArg Prod.snd h
  ext x
  by_cases hx : x∈A
  · simpa [hx] using (show x∈T∩A ↔ x∈W∩A by rw [h2])
  simpa [hx] using (show x∈A∪T ↔ x∈A∪W by rw [h1])

theorem trim_high_v53 {C : Family α}
    (hc : ∀ T∈C,T∈F ∧ T.card=4) (A : Finset α) (hA : A∈F)
    (hn : (activeGround F).card=11) (h7 : 7≤A.card) :
    (∑ T∈C,quadCutV51 (elevenTrimCrownV51 F) T A) ≤ 92 := by
  let D := activeGround F \ A
  have hd : D.card + A.card = 11 :=
    (Finset.card_sdiff_add_card_eq_card (crown_member_ground hA)).trans hn
  have hsub : C.filter (fun T=>Disjoint A T) ⊆ D.powersetCard 4 := by
    intro T ht
    obtain ⟨hm,hdis⟩ := Finset.mem_filter.mp ht
    obtain ⟨hf,h4⟩ := hc T hm
    exact Finset.mem_powersetCard.mpr ⟨fun _ h => Finset.mem_sdiff.mpr
      ⟨crown_member_ground hf h,fun ha=>Finset.disjoint_left.mp hdis ha h⟩,h4⟩
  have hcap := Finset.card_le_card hsub
  rw [Finset.card_powersetCard] at hcap
  have hi : (C.filter (fun T=>(A∩T).card=1)).card ≤ A.card*(D.card.choose 3) := by
    let g : Finset α → Finset α × Finset α := fun T => (T∩A,T\A)
    rw [←Finset.card_powersetCard,←Nat.choose_one_right A.card,←Finset.card_powersetCard,
      ←Finset.card_product]
    apply Finset.card_le_card_of_injOn g
    · intro T ht
      obtain ⟨hm,h1⟩ := Finset.mem_filter.mp ht
      obtain ⟨hf,h4⟩ := hc T hm
      have h1' : (T∩A).card=1 := by rw [Finset.inter_comm,h1]
      have hsub : T\A⊆D := by
        intro x hx
        obtain ⟨hx,hxA⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨crown_member_ground hf hx,hxA⟩
      have hsize := Finset.card_sdiff_add_card_inter T A
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,h1'⟩,
        Finset.mem_powersetCard.mpr ⟨hsub,by change (T\A).card=3; omega⟩⟩
    · intro X hx Y hy he
      have h1 : X∩A=Y∩A := congrArg Prod.fst he
      have h2 : X\A=Y\A := congrArg Prod.snd he
      calc
        X = X\A ∪ X∩A := (Finset.sdiff_union_inter _ _).symm
        _ = Y\A ∪ Y∩A := by rw [h1,h2]
        _ = Y := Finset.sdiff_union_inter _ _
  have h : (∑ T∈C,quadCutV51 (elevenTrimCrownV51 F) T A) ≤ ∑ T∈C,
      (8*(if Disjoint A T then 1 else 0) + 3*(if (A∩T).card=1 then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    have he : Disjoint A T ↔ (A∩T).card=0 :=
      Finset.disjoint_iff_inter_eq_empty.trans Finset.card_eq_zero.symm
    unfold quadCutV51
    simp only [he]
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_boole,
    Finset.sum_boole,Nat.cast_id,Nat.cast_id] at h
  have hc4 : D.card≤4 := by omega
  have hc1 : D.card.choose 4 ≤ 1 := by interval_cases D.card <;> decide
  have h28 : A.card*(D.card.choose 3) ≤ 28 := by
    rw [show A.card=11-D.card by omega]
    interval_cases D.card <;> decide
  omega

theorem trim_column_v53 (R : Root F) (hn : (activeGround F).card=11)
    {C : Family α}
    (hs : ∀ T∈C,T∈F ∧ T.card=4) (A : Finset α) (hA : A∈F) :
    (∑ T∈C,quadCutV51 (elevenTrimCrownV51 F) T A) ≤
      (8*(elevenNineRowsV51 F).card) * (if 5≤A.card then 1 else 0) +
      (46+18*(elevenNineRowsV51 F).card) * (A.card-5) := by
  let B := elevenTrimCrownV51 F
  have h9 : ∀ T, A∪T∈B → 9≤(A∪T).card := by
    intro T h
    exact (Finset.mem_filter.mp h).2
  by_cases hl : A.card≤4
  · have he : (∑ T∈C,quadCutV51 B T A)=0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_le A T
      have hnot : A ∪ T ∉ B := fun h=>by have := h9 T h; omega
      simp [quadCutV51,hnot]
    exact he.le.trans (Nat.zero_le _)
  have hp := trim_pair_v53 hs A
  by_cases h5 : A.card=5
  · rw [h5] at hp
    change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=9)).card ≤ (elevenNineRowsV51 F).card * 1 at hp
    have h : (∑ T∈C, quadCutV51 B T A) ≤
        ∑ T∈C, (if A∪T∈B ∧ (A∪T).card=9 then 8 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_le A T
      by_cases hm : A∪T∈B
      · have := h9 T hm
        simp only [quadCutV51,hm,show (A∪T).card=9 by omega, true_and, if_true]
        split_ifs <;> omega
      · simp [quadCutV51,hm]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    change (∑ T∈C,quadCutV51 B T A) ≤ _
    rw [if_pos (by omega : 5≤A.card),show A.card-5=0 by omega,mul_zero,mul_one]; omega
  by_cases h6 : A.card=6
  · rw [h6] at hp
    change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=9)).card ≤ (elevenNineRowsV51 F).card * 6 at hp
    let D := activeGround F \ A
    have hd : D.card + A.card = 11 :=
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
         3*(if A∪T∈B ∧ (A∪T).card=9 then 1 else 0)) := by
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
    rw [if_pos (by omega : 5≤A.card),show A.card-5=1 by omega,mul_one,mul_one]; omega
  have hh := trim_high_v53 hs A hA hn (by omega)
  have h := Nat.mul_le_mul (show 46≤46+18*(elevenNineRowsV51 F).card by omega) (show 2≤A.card-5 by omega)
  omega

#print axioms trim_column_v53
end Frankl78
