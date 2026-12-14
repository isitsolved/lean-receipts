import Frankl78.TwelveQuadV51
import Frankl78.MainV50

/-! On twelve points a union of size ten in the actual crown omits a matching
edge. The omitted edge and the intersection with the fixed row determine the
other set. This simultaneously counts the exceptional triples and quads. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 1500000

theorem twelve_pair_count_one_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hone : (crownPairsActualV24 F).card≤1) (_hspan : R.k ≤ R.h+8) {C : Family α} {r : ℕ}
    (hs : ∀ T∈C,T∈F ∧ T.card=r) (A : Finset α) (_hA : A∈F) :
    (C.filter (fun T=>A∪T∈actualCrownV23 F ∧ (A∪T).card=10)).card ≤
      A.card.choose (A.card+r-10) := by
  let U := activeGround F
  let D := U \ A
  let K := (crownPairsActualV24 F).filter (fun B => B ⊆ D)
  have hk : K.card≤1 := (Finset.card_filter_le _ _).trans hone
  apply le_trans _ (show K.card * A.card.choose (A.card+r-10) ≤ A.card.choose (A.card+r-10) by
    simpa using Nat.mul_le_mul_right (A.card.choose (A.card+r-10)) hk)
  rw [←Finset.card_powersetCard,←Finset.card_product]
  let g : Finset α → Finset α × Finset α := fun T => (U \ (A∪T),T∩A)
  apply Finset.card_le_card_of_injOn g
  · intro T ht
    obtain ⟨htC,hmem,h10⟩ := Finset.mem_filter.mp ht
    have hr := (hs T htC).2
    apply Finset.mem_product.mpr
    constructor
    · change U \ (A ∪ T) ∈ K
      rcases Finset.mem_insert.mp hmem with eq|hi
      · rw [eq] at h10
        omega
      obtain ⟨v,hv,hvAT⟩ := Finset.mem_image.mp hi
      let B := missingV23 F v
      have hb : B ⊆ U := missing_subset_ground_v23 hv
      have hEq : U \ B = A ∪ T := hvAT
      have hh := Finset.card_sdiff_add_card_eq_card hb
      rw [hEq, show U.card=12 from hn] at hh
      have h2 : B.card=2 := by omega
      have he : U \ (A∪T) = B := by
        rw [←hEq]
        ext x
        have : x∈B → x∈U := fun h => hb h
        simp only [Finset.mem_sdiff]
        tauto
      have hBD : B ⊆ D := by
        rw [←he]
        exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left
      rw [he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨v,Finset.mem_filter.mpr ⟨hv,h2⟩,rfl⟩,hBD⟩
    · change T∩A∈A.powersetCard (A.card+r-10)
      have hu := Finset.card_union_add_card_inter A T
      refine Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,?_⟩
      rw [Finset.inter_comm]
      omega
  · intro X hx Y hy he
    have h1 : U \ (A∪X) = U \ (A∪Y) := congrArg Prod.fst he
    have h2 : X∩A=Y∩A := congrArg Prod.snd he
    ext x
    have hxu : x∈X → x∈U := fun h=>crown_member_ground (hs X (Finset.mem_filter.mp hx).1).1 h
    have hyu : x∈Y → x∈U := fun h=>crown_member_ground (hs Y (Finset.mem_filter.mp hy).1).1 h
    have hh1 := Finset.ext_iff.mp h1 x
    have hh2 := Finset.ext_iff.mp h2 x
    simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter] at hh1 hh2
    tauto

theorem twelve_one_triple_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hone : (crownPairsActualV24 F).card≤1) (hspan : R.k ≤ R.h+8) {C : Family α} (hs : C ⊆ crownTriplesV22 F)
    (A : Finset α) (hA : A∈F) :
    3*(∑ T∈C,actualChargeV50 F T A) ≤ max 6 (min (4*C.card) (C.card+6))*(A.card-5) := by
  by_cases hsmall : A.card≤6
  · have he : (∑ T∈C,actualChargeV50 F T A) = 0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h3 := (Finset.mem_filter.mp (hs ht)).2
      have hu := Finset.card_union_le A T
      have hnot : A ∪ T ∉ actualCrownV23 F := by
        intro h
        have := crown_row_size_v30 R hspan h
        omega
      unfold actualChargeV50
      rw [if_neg hnot]
    rw [he,mul_zero]
    exact Nat.zero_le _
  by_cases ha : A.card=7
  · have hp := twelve_pair_count_one_v51 R hn hone hspan (C:=C) (r:=3)
      (fun _ h=>Finset.mem_filter.mp (hs h)) A hA
    rw [ha] at hp
    change _ ≤ 1 at hp
    have h : (∑ T∈C, actualChargeV50 F T A) ≤
        ∑ T∈C, (if A∪T∈actualCrownV23 F ∧ (A∪T).card=10 then 4 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro T ht
      have h3 := (Finset.mem_filter.mp (hs ht)).2
      have hu := Finset.card_union_le A T
      by_cases hm : A∪T∈actualCrownV23 F
      · have := crown_row_size_v30 R hspan hm
        simp only [actualChargeV50, hm, show (A∪T).card=10 by omega, and_self, if_true]
        split <;> omega
      · simp [actualChargeV50,hm]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    rw [ha,show (7:ℕ)-5=2 from rfl]
    omega
  have h2 := (disjoint_triple_count_v50 R hs A hA (by omega)).1
  have h : (∑ T∈C,actualChargeV50 F T A) ≤ ∑ T∈C, (1 + 3*(if Disjoint A T then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    unfold actualChargeV50
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  have h4 : (∑ T∈C,actualChargeV50 F T A) ≤ ∑ _T∈C,(4:ℕ) := by
    apply Finset.sum_le_sum
    intro T _
    unfold actualChargeV50
    split_ifs <;> omega
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h4
  rw [Nat.mul_comm (max 6 (min (4*C.card) (C.card+6)))]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem twelve_one_quad_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hone : (crownPairsActualV24 F).card≤1) (hspan : R.k ≤ R.h+8) {C : Family α}
    (hs : ∀ T∈C,T∈F ∧ T.card=4) (A : Finset α) (hA : A∈F) :
    3*(∑ T∈C,quadCutV51 (actualCrownV23 F) T A) ≤ 104*(A.card-5) := by
  let B := actualCrownV23 F
  by_cases h6 : A.card≤6
  · have h := twelve_quad_column_v51 R hn hspan hs A hA
    by_cases he : A.card=6
    · have hp := twelve_pair_count_one_v51 R hn hone hspan hs A hA
      rw [he] at hp
      change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=10)).card ≤ 1 at hp
      have h' : (∑ T∈C, quadCutV51 B T A) ≤
          ∑ T∈C, (if A∪T∈B ∧ (A∪T).card=10 then 8 else 0 : ℕ) := by
        apply Finset.sum_le_sum
        intro T ht
        have h4 := (hs T ht).2
        have hu := Finset.card_union_le A T
        by_cases hm : A∪T∈B
        · have := crown_row_size_v30 R hspan hm
          simp only [quadCutV51,hm,show (A∪T).card=10 by omega, true_and, if_true]
          split_ifs <;> omega
        · simp [quadCutV51,hm]
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h'
      change 3*(∑ T∈C,quadCutV51 B T A) ≤ _
      omega
    omega
  have hp := twelve_pair_count_one_v51 R hn hone hspan hs A hA
  by_cases h7 : A.card=7
  · rw [h7] at hp
    change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=10)).card ≤ 7 at hp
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
    change 3*(∑ T∈C,quadCutV51 B T A) ≤ _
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
  change 3*(∑ T∈C,quadCutV51 B T A) ≤ _
  omega

#print axioms twelve_one_quad_v51
end Frankl78
