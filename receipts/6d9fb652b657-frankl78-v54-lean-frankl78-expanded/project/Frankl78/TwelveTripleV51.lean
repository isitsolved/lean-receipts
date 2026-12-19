import Frankl78.TwelvePairV51

/-! At most two matching pairs lie in the five-point complement of a
seven-set. All actual-crown exits with a triple must then use one of those
two pairs. The eight-set case uses the disjoint triple count instead. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem actual_charge_column_twelve_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hspan : R.k ≤ R.h+8) {C : Family α} (hs : C ⊆ crownTriplesV22 F)
    (A : Finset α) (hA : A∈F) :
    3*(∑ T∈C,actualChargeV50 F T A) ≤ max 12 (C.card+6)*(A.card-5) := by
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
  · have hp := twelve_pair_count_v51 R hn hspan (C:=C) (r:=3)
      (fun _ h=>Finset.mem_filter.mp (hs h)) A hA
    rw [ha] at hp
    change _ ≤ 2 at hp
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
  rw [Nat.mul_comm (max 12 (C.card+6))]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem actual_charge_sum_twelve_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hspan : R.k ≤ R.h+8) {C G : Family α} (hs : C ⊆ crownTriplesV22 F)
    (hg : G ⊆ F) {m : ℕ} (hT : ∀ T∈C, m ≤ ∑ A∈G,actualChargeV50 F T A) :
    3*(C.card*m) ≤ max 12 (C.card+6)*(∑ A∈G,(A.card-5)) := by
  have h := Finset.sum_le_sum hT
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_comm] at h
  apply (Nat.mul_le_mul_left 3 h).trans
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun A ha=>actual_charge_column_twelve_v51 R hn hspan hs A (hg ha))

theorem actual_charge_row_twelve_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hk0 : 33≤R.k) (hk : R.k≤34) (hspan : R.k ≤ R.h+8) {T : Finset α} (hT : T∈F) (ht : T.card=3) :
    26 ≤ ∑ A∈actualResidualV25 F, actualChargeV50 F T A := by
  have hall := actual_fibre_bound_v50 R hspan hT ht
  dsimp only at hall
  have hc := actual_residual_card_v25 R
  have hf := R.size
  have hs : (∑ x∈T, freq (actualResidualV25 F) x) ≤ ∑ _x∈T,(R.k-12) := by
    apply Finset.sum_le_sum
    intro x hx
    have := root_residual_column_cap_v25 R hspan (crown_member_ground hT hx)
    omega
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,ht] at hs
  omega

theorem actual_double_count_twelve_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hk0 : 33≤R.k) (hk : R.k≤34) (hspan : R.k ≤ R.h+8) :
    let G := (F.erase ∅) \ actualCrownV23 F
    let a := (crownTriplesV22 G).card
    78*a ≤ max 12 (a+6) * (∑ A∈G, (A.card-5)) := by
  let G := (F.erase ∅) \ actualCrownV23 F
  let C := crownTriplesV22 G
  have hg : actualResidualV25 F ⊆ F := Finset.sdiff_subset
  have hs : C ⊆ crownTriplesV22 F := by
    intro T ht
    obtain ⟨hm,h3⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h3⟩
  have hh := actual_charge_sum_twelve_v51 R hn hspan hs hg (m:=26)
    (fun T ht=>actual_charge_row_twelve_v51 R hn hk0 hk hspan (Finset.mem_filter.mp (hs ht)).1
      (Finset.mem_filter.mp (hs ht)).2)
  have heg : G=(actualResidualV25 F).erase ∅ := by
    ext A
    simp [G,actualResidualV25,and_assoc,and_left_comm,and_comm]
  have he : (∑ A∈actualResidualV25 F,(A.card-5)) = ∑ A∈G,(A.card-5) := by
    rw [heg]
    by_cases h0 : (∅ : Finset α)∈actualResidualV25 F
    · simpa using (Finset.sum_erase_add _ (fun A : Finset α=>A.card-5) h0).symm
    · rw [Finset.erase_eq_of_not_mem h0]
  rw [he] at hh
  change 78*C.card ≤ max 12 (C.card+6)*(∑ A∈G, (A.card-5))
  omega
#print axioms actual_double_count_twelve_v51
end Frankl78
