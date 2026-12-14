import Frankl78.MatchingPairV53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2700000

theorem fourteen_pair_count_v53 (R : Root F) (hn : (activeGround F).card=14)
    (hspan : R.k ≤ R.h+8) {C : Family α} {r : ℕ}
    (hs : ∀ T∈C,T∈F ∧ T.card=r) (A : Finset α) (hA : A∈F) :
    (C.filter (fun T=>A∪T∈actualCrownV23 F ∧ (A∪T).card=12)).card ≤
      (min ((14-A.card)/2) (crownPairsActualV24 F).card) * A.card.choose (A.card+r-12) := by
  let U := activeGround F
  let D := U \ A
  let K := (crownPairsActualV24 F).filter (fun B => B ⊆ D)
  have hd : D.card+A.card=14 :=
    (Finset.card_sdiff_add_card_eq_card (crown_member_ground hA)).trans hn
  have hk : K.card ≤ (14-A.card)/2 := by
    have h := crown_matching_inside_v22 (D:=D) (root_crown_pairs_actual_v24 R hspan) (le_refl _)
    rw [show 14-A.card=D.card by omega]
    exact h.trans (min_le_right _ _)
  apply le_trans _ (Nat.mul_le_mul_right _ (le_min hk (Finset.card_filter_le _ _)))
  rw [←Finset.card_powersetCard,←Finset.card_product]
  let g : Finset α → Finset α × Finset α := fun T => (U \ (A∪T),T∩A)
  apply Finset.card_le_card_of_injOn g
  · intro T ht
    obtain ⟨htC,hmem,h11⟩ := Finset.mem_filter.mp ht
    have hr := (hs T htC).2
    apply Finset.mem_product.mpr
    constructor
    · change U \ (A ∪ T) ∈ K
      rcases Finset.mem_insert.mp hmem with eq|hi
      · rw [eq] at h11
        omega
      obtain ⟨v,hv,hvAT⟩ := Finset.mem_image.mp hi
      let B := missingV23 F v
      have hb : B ⊆ U := missing_subset_ground_v23 hv
      have hEq : U \ B = A ∪ T := hvAT
      have hh := Finset.card_sdiff_add_card_eq_card hb
      rw [hEq, show U.card=14 from hn] at hh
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
    · change T∩A∈A.powersetCard (A.card+r-12)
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

theorem actual_charge_column_fourteen_v53 (R : Root F) (hn : (activeGround F).card=14)
    (hspan : R.k ≤ R.h+8) {C : Family α} (hs : C ⊆ crownTriplesV22 F)
    (A : Finset α) (hA : A∈F) :
    5*(∑ T∈C,actualChargeV50 F T A) ≤ max 10 (C.card+6)*(A.card-5) := by
  by_cases hsmall : A.card≤8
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
  have h4 : (∑ T∈C, actualChargeV50 F T A) ≤ C.card*4 := by
    have h : (∑ T∈C, actualChargeV50 F T A) ≤ ∑ _T∈C, (4:ℕ) := by
      apply Finset.sum_le_sum
      intro T _
      unfold actualChargeV50
      split_ifs <;> omega
    simpa using h
  by_cases ha : A.card=9
  · have hp := fourteen_pair_count_v53 R hn hspan (C:=C) (r:=3)
      (fun _ h=>Finset.mem_filter.mp (hs h)) A hA
    rw [ha] at hp
    change _ ≤ min 2 (crownPairsActualV24 F).card * 1 at hp
    have h : (∑ T∈C, actualChargeV50 F T A) ≤
        ∑ T∈C, (if A∪T∈actualCrownV23 F ∧ (A∪T).card=12 then 4 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro T ht
      have h3 := (Finset.mem_filter.mp (hs ht)).2
      have hu := Finset.card_union_le A T
      by_cases hm : A∪T∈actualCrownV23 F
      · have := crown_row_size_v30 R hspan hm
        simp only [actualChargeV50, hm, show (A∪T).card=12 by omega, and_self, if_true]
        split <;> omega
      · simp [actualChargeV50,hm]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    rw [ha,show (9:ℕ)-5=4 from rfl]
    omega
  have h2 := (disjoint_triple_count_v50 R hs A hA (by omega)).1
  have h : (∑ T∈C,actualChargeV50 F T A) ≤ ∑ T∈C, (1 + 3*(if Disjoint A T then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    unfold actualChargeV50
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  rw [Nat.mul_comm (max _ _)]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem fourteen_short_hits_v53 (R : Root F) (hn : (activeGround F).card=14)
    (hspan : R.k≤R.h+8) {T : Finset α} (hT : T∈F) (ht : T.card=3) :
    (∑ A∈actualResidualV25 F,(if A.card+5=(activeGround F).card ∧ A∪T∈actualCrownV23 F then 1 else 0 : ℕ)) ≤ (crownPairsActualV24 F).card := by
  let H := actualResidualV25 F
  let K := H.filter (fun A=>A.card=9)
  have hk : ∀ A∈K,A∈F ∧ A.card=9 := by
    intro A ha
    obtain ⟨hm,h8⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_sdiff.mp hm).1,h8⟩
  have hp := fourteen_pair_count_v53 R hn hspan hk T hT
  rw [ht] at hp
  change _ ≤ min 5 (crownPairsActualV24 F).card*1 at hp
  rw [mul_one] at hp

  rw [Finset.sum_boole,Nat.cast_id]
  apply le_trans _ (hp.trans (min_le_right _ _))
  apply Finset.card_le_card
  intro A ha
  obtain ⟨hm,h8,he⟩ := Finset.mem_filter.mp ha
  have hh := crown_row_size_v30 R hspan he
  have hu := Finset.card_union_le A T
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm,by show A.card=9;omega⟩,by rw [Finset.union_comm];exact he,
    by rw [Finset.union_comm];omega⟩

#print axioms actual_charge_column_fourteen_v53
#print axioms fourteen_short_hits_v53
end Frankl78
