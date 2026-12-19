import Frankl78.QuadLargeV49
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2000000

def quadChargeV50 (T A : Finset α) : ℕ :=
  if 12≤(A∪T).card+1 then (if Disjoint A T then 8 else 3) else 0

theorem quad_charge_column_v50 {C : Family α}
    (hc : ∀ T∈C,T∈F ∧ T.card=4) (A : Finset α) (hA : A∈F)
    (hn : (activeGround F).card=12) :
    3*(∑ T∈C,quadChargeV50 T A) ≤ max 60 (3*C.card+5)*(A.card-5) := by
  by_cases hsmall : A.card<7
  · have he : (∑ T∈C,quadChargeV50 T A) = 0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h4 := (hc T ht).2
      have := Finset.card_union_le A T
      unfold quadChargeV50
      rw [if_neg (by omega)]
    rw [he,mul_zero]; omega
  let D := activeGround F \ A
  have hd : D.card + A.card = (activeGround F).card :=
    Finset.card_sdiff_add_card_eq_card (crown_member_ground hA)
  have sub : C.filter (fun T=>Disjoint A T) ⊆ D.powersetCard 4 := by
    intro T ht
    obtain ⟨hm,hdis⟩ := Finset.mem_filter.mp ht
    obtain ⟨hf,h4⟩ := hc T hm
    exact Finset.mem_powersetCard.mpr ⟨fun _ h => Finset.mem_sdiff.mpr
      ⟨crown_member_ground hf h,fun ha=>Finset.disjoint_left.mp hdis ha h⟩,h4⟩
  have hcap := Finset.card_le_card sub
  rw [Finset.card_powersetCard] at hcap
  rw [Nat.mul_comm (max _ _)]
  by_cases hh : A.card = 7
  · have h : (∑ T∈C,quadChargeV50 T A) ≤ ∑ T∈C, 8*(if Disjoint A T then 1 else 0) := by
      apply Finset.sum_le_sum
      intro T ht
      have h4 := (hc T ht).2
      have hu := Finset.card_union_add_card_inter A T
      have he : 12≤(A∪T).card+1 → Disjoint A T := by
        intro h
        rw [Finset.disjoint_iff_inter_eq_empty,←Finset.card_eq_zero]
        omega
      unfold quadChargeV50
      by_cases e : 12 ≤ (A∪T).card+1
      · rw [if_pos e, if_pos (he e), if_pos (he e)]
      · rw [if_neg e]; omega
    rw [← Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at h
    rw [show D.card=5 by omega] at hcap
    change (C.filter (fun T => Disjoint A T)).card ≤ 5 at hcap
    rw [hh]
    omega
  have h : (∑ T∈C,quadChargeV50 T A) ≤ ∑ T∈C, (3 + 5*(if Disjoint A T then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    unfold quadChargeV50
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have h4 : D.card≤4 := by omega
  have hds : D.card.choose 4 ≤ 1 := by
    interval_cases D.card <;> decide
  exact Nat.mul_le_mul (by omega) (by omega)

theorem quad_charge_sum_v50 (_R : Root F) {C G : Family α}
    (hc : ∀ T∈C,T∈F ∧ T.card=4) (hg : G⊆F) (hn : (activeGround F).card=12)
    (hf : ∀ T∈C,28 ≤ ∑ A∈G,quadChargeV50 T A) :
    3*(C.card*28) ≤ max 60 (3*C.card+5)*(∑ A∈G, (A.card-5)) := by
  have h := Finset.sum_le_sum hf
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_comm] at h
  apply (Nat.mul_le_mul_left 3 h).trans
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun A ha=>quad_charge_column_v50 hc A (hg ha) hn)
#print axioms quad_charge_sum_v50
end Frankl78
