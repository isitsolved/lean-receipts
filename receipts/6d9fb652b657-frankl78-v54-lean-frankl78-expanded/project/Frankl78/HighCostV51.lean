import Frankl78.PentWeightV51
import Frankl78.OrdWeightV51

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

/-- The first rank capable of reaching a deleted row only contributes
disjoint partners. At higher ranks, at most one partner is disjoint. -/
theorem high_cost_v51 {B C : Family α} {r w : ℕ}
    (hcut : ∀ X∈B,(activeGround F).card ≤ X.card+1)
    (hc : ∀ T∈C,T∈F ∧ T.card=r)
    {v : Family α → Finset α → Finset α → ℕ}
    (hv : ∀ T A, v B T A = w*(if A∪T∈B ∧ (A∩T).card≤1 then 1 else 0) +
        5*(if A∪T∈B ∧ Disjoint A T then 1 else 0))
    (A : Finset α) (hA : A∈F) (p M l : ℕ)
    (h1 : p*((w+5)*(r+1)) ≤ M*((activeGround F).card-r-1-l))
    (h2 : p*(w*C.card+5) ≤ M*((activeGround F).card-r-l)) :
    p*(∑ T∈C,v B T A) ≤ M*(A.card-l) := by
  let D := activeGround F \ A
  have hd : D.card+A.card=(activeGround F).card :=
    Finset.card_sdiff_add_card_eq_card (crown_member_ground hA)
  have hdis : C.filter (fun T=>Disjoint A T) ⊆ D.powersetCard r := by
    intro T ht
    obtain ⟨hm,h⟩ := Finset.mem_filter.mp ht
    obtain ⟨hf,hr⟩ := hc T hm
    exact Finset.mem_powersetCard.mpr ⟨fun _ hx=>Finset.mem_sdiff.mpr
      ⟨crown_member_ground hf hx,fun ha=>Finset.disjoint_left.mp h ha hx⟩,hr⟩
  have hcap := Finset.card_le_card hdis
  rw [Finset.card_powersetCard] at hcap
  by_cases hsmall : A.card+r+1 < (activeGround F).card
  · have hz : (∑ T∈C,v B T A)=0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have he : A∪T∉B := by
        intro h
        have := hcut _ h
        have := (hc T ht).2
        have := Finset.card_union_le A T
        omega
      simp [hv,he]
    rw [hz,mul_zero]
    omega
  by_cases heq : A.card+r+1 = (activeGround F).card
  · have hb : (∑ T∈C,v B T A) ≤ ∑ T∈C,(w+5)*(if Disjoint A T then 1 else 0) := by
      apply Finset.sum_le_sum
      intro T ht
      have hu : A∪T∈B → Disjoint A T := by
        intro h
        have := hcut _ h
        have := (hc T ht).2
        have := Finset.card_union_add_card_inter A T
        rw [Finset.disjoint_iff_inter_eq_empty,←Finset.card_eq_zero]
        omega
      rw [hv]
      by_cases h : A∪T∈B
      · simp only [h,hu h,true_and,if_true,mul_one]; split_ifs <;> omega
      · simp [h]
    rw [←Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at hb
    rw [show D.card = r+1 by omega,Nat.choose_succ_self_right] at hcap
    exact (Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_left _ hcap))).trans
      (h1.trans (Nat.mul_le_mul_left _ (by omega)))
  have hsmall' : D.card.choose r ≤ 1 := by
    by_cases h : D.card=r
    · simp [h]
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    omega
  have hb : (∑ T∈C,v B T A) ≤ ∑ T∈C,(w+5*(if Disjoint A T then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    rw [hv]
    by_cases h : A∪T∈B
    · simp only [h,true_and]; split_ifs <;> omega
    · simp [h]
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum,
    Finset.sum_boole,Nat.cast_id,Nat.mul_comm C.card] at hb
  have h : (∑ T∈C,v B T A) ≤ w*C.card+5 := by omega
  exact (Nat.mul_le_mul_left _ h).trans (h2.trans (Nat.mul_le_mul_left _ (by omega)))

#print axioms high_cost_v51
end Frankl78
