import Frankl78.ThirteenPairV51

/-! At most two matching pairs lie in the five-point complement of a
eight-set. All actual-crown exits with a triple must then use one of those
two pairs. The nine-set case uses the disjoint triple count instead. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem actual_charge_column_thirteen_v51 (R : Root F) (hn : (activeGround F).card=13)
    (hspan : R.k ≤ R.h+8) {C : Family α} (hs : C ⊆ crownTriplesV22 F)
    (A : Finset α) (hA : A∈F) :
    12*(∑ T∈C,actualChargeV50 F T A) ≤ min (16*C.card) (max 32 (3*(C.card+6)))*(A.card-5) := by
  by_cases hsmall : A.card≤7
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
  by_cases ha : A.card=8
  · have hp := thirteen_pair_count_v51 R hn hspan (C:=C) (r:=3)
      (fun _ h=>Finset.mem_filter.mp (hs h)) A hA
    rw [ha] at hp
    change _ ≤ 2 at hp
    have h : (∑ T∈C, actualChargeV50 F T A) ≤
        ∑ T∈C, (if A∪T∈actualCrownV23 F ∧ (A∪T).card=11 then 4 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro T ht
      have h3 := (Finset.mem_filter.mp (hs ht)).2
      have hu := Finset.card_union_le A T
      by_cases hm : A∪T∈actualCrownV23 F
      · have := crown_row_size_v30 R hspan hm
        simp only [actualChargeV50, hm, show (A∪T).card=11 by omega, and_self, if_true]
        split <;> omega
      · simp [actualChargeV50,hm]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    rw [ha,show (8:ℕ)-5=3 from rfl]
    omega
  have h2 := (disjoint_triple_count_v50 R hs A hA (by omega)).1
  have h : (∑ T∈C,actualChargeV50 F T A) ≤ ∑ T∈C, (1 + 3*(if Disjoint A T then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    unfold actualChargeV50
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  have hmin : 3*(∑ T∈C,actualChargeV50 F T A) ≤ min (16*C.card) (max 32 (3*(C.card+6))) :=
    le_min (by omega) (by omega)
  rw [show (12:ℕ)=4*3 from rfl, Nat.mul_assoc, Nat.mul_comm (min _ _)]
  exact Nat.mul_le_mul (by omega) hmin

#print axioms actual_charge_column_thirteen_v51
end Frankl78
