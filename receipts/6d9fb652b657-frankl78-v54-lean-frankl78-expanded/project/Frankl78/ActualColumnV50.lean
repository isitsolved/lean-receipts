import Frankl78.ActualSixV50
import Frankl78.CrownMateBudgetV45

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

/-- A row of rank at most five cannot reach the actual crown with a triple.
At rank six the special bound comes from the matching. Above rank six the
complement has at most four points, hence at most two disjoint triples. -/
theorem actual_charge_column_v50 (R : Root F) (hn : (activeGround F).card=11)
    (hspan : R.k ≤ R.h+8) {C : Family α} (hs : C ⊆ crownTriplesV22 F)
    (A : Finset α) (hA : A∈F) :
    2*(∑ T∈C,actualChargeV50 F T A) ≤ max 16 (C.card+6)*(A.card-5) := by
  by_cases hsmall : A.card≤5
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
  by_cases ha : A.card=6
  · have := actual_charge_six_v50 R hn hspan hs A hA ha
    rw [ha,show (6:ℕ)-5=1 from rfl,mul_one]
    omega
  have h2 := (disjoint_triple_count_v50 R hs A hA (by omega)).1
  have h : (∑ T∈C,actualChargeV50 F T A) ≤ ∑ T∈C, (1 + 3*(if Disjoint A T then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    unfold actualChargeV50
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  rw [Nat.mul_comm (max 16 (C.card+6))]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem actual_charge_sum_v50 (R : Root F) (hn : (activeGround F).card=11)
    (hspan : R.k ≤ R.h+8) {C G : Family α} (hs : C ⊆ crownTriplesV22 F)
    (hg : G ⊆ F) {m : ℕ} (hT : ∀ T∈C, m ≤ ∑ A∈G,actualChargeV50 F T A) :
    2*(C.card*m) ≤ max 16 (C.card+6)*(∑ A∈G,(A.card-5)) := by
  have h := Finset.sum_le_sum hT
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_comm] at h
  apply (Nat.mul_le_mul_left 2 h).trans
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun A ha=>actual_charge_column_v50 R hn hspan hs A (hg ha))

#print axioms actual_charge_column_v50
#print axioms actual_charge_sum_v50
end Frankl78
