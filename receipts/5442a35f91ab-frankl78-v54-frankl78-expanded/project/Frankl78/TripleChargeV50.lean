import Frankl78.TailSixV50
import Frankl78.QuadLargeV49
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2000000

/-- Weight contributed by an exceptional row to a triple. -/
def chargeV50 (n : ℕ) (T A : Finset α) : ℕ :=
  if n≤(A∪T).card+1 then (if Disjoint A T then 4 else 1) else 0

theorem disjoint_triple_count_v50 (R : Root F) {C : Family α}
    (hs : C ⊆ crownTriplesV22 F) (A : Finset α) (hA : A∈F)
    (hn : (activeGround F).card ≤ A.card+4) :
    (C.filter (fun T=>Disjoint A T)).card ≤ 2 ∧
    ((activeGround F).card ≤ A.card+3 → (C.filter (fun T=>Disjoint A T)).card ≤ 1) := by
  let D := activeGround F \ A
  have hd : D.card + A.card = (activeGround F).card :=
    Finset.card_sdiff_add_card_eq_card (crown_member_ground hA)
  have sub : C.filter (fun T=>Disjoint A T) ⊆ (crownTriplesV22 F).filter (fun T=>T⊆D) := by
    intro T ht
    obtain ⟨hm,hdis⟩ := Finset.mem_filter.mp ht
    have hf := (Finset.mem_filter.mp (hs hm)).1
    exact Finset.mem_filter.mpr ⟨hs hm,fun _ h => Finset.mem_sdiff.mpr
      ⟨crown_member_ground hf h,fun ha=>Finset.disjoint_left.mp hdis ha h⟩⟩
  refine ⟨(Finset.card_le_card sub).trans (tiny_triples_v50 R D (by omega)),?_⟩
  intro hn'
  have sub' : (crownTriplesV22 F).filter (fun T=>T⊆D) ⊆ {D} := by
    intro T ht
    obtain ⟨hm,htd⟩ := Finset.mem_filter.mp ht
    have h3 := (Finset.mem_filter.mp hm).2
    exact Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le htd (by omega))
  exact (Finset.card_le_card (Finset.Subset.trans sub sub')).trans (by simp)

theorem charge_column_v50 (R : Root F) {C : Family α}
    (hs : C ⊆ crownTriplesV22 F) (A : Finset α) (hA : A∈F)
    {n L : ℕ} (hn : (activeGround F).card=n) (hn10 : 10≤n)
    (hL : C.card+3≤L) (hpay : (n-8)*8 ≤ L*(n-9)) :
    (n-8)*(∑ T∈C,chargeV50 n T A) ≤ L*(A.card-5) := by
  by_cases hsmall : A.card+4 < n
  · have he : (∑ T∈C,chargeV50 n T A) = 0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h3 := (Finset.mem_filter.mp (hs ht)).2
      have := Finset.card_union_le A T
      unfold chargeV50
      rw [if_neg (by omega)]
    rw [he,mul_zero]; omega
  obtain ⟨h2,h1⟩ := disjoint_triple_count_v50 R hs A hA (by omega)
  by_cases hh : A.card+3 < n
  · have h : (∑ T∈C,chargeV50 n T A) ≤ ∑ T∈C, 4*(if Disjoint A T then 1 else 0) := by
      apply Finset.sum_le_sum
      intro T ht
      have h3 := (Finset.mem_filter.mp (hs ht)).2
      have hu := Finset.card_union_add_card_inter A T
      have hd : n≤(A∪T).card+1 → Disjoint A T := by
        intro h
        rw [Finset.disjoint_iff_inter_eq_empty,←Finset.card_eq_zero]
        omega
      unfold chargeV50
      by_cases e : n ≤ (A∪T).card+1
      · rw [if_pos e, if_pos (hd e), if_pos (hd e)]
      · rw [if_neg e]; omega
    rw [← Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at h
    have hb := Nat.mul_le_mul_left (n-8) (show (∑ T∈C,chargeV50 n T A) ≤ 8 by omega)
    exact hb.trans (hpay.trans (Nat.mul_le_mul_left L (by omega)))
  have h : (∑ T∈C,chargeV50 n T A) ≤ ∑ T∈C, (1 + 3*(if Disjoint A T then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    unfold chargeV50
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  have := h1 (by omega)
  rw [Nat.mul_comm L]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem charge_sum_v50 (R : Root F) {C G : Family α}
    (hs : C ⊆ crownTriplesV22 F) (hg : G ⊆ F)
    {n L m : ℕ} (hn : (activeGround F).card=n) (hn10 : 10≤n)
    (hL : C.card+3≤L) (hpay : (n-8)*8 ≤ L*(n-9))
    (hT : ∀ T∈C, m ≤ ∑ A∈G,chargeV50 n T A) :
    (n-8)*(C.card*m) ≤ L*(∑ A∈G,(A.card-5)) := by
  have h := Finset.sum_le_sum hT
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_comm] at h
  apply (Nat.mul_le_mul_left (n-8) h).trans
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun A ha=>charge_column_v50 R hs A (hg ha) hn hn10 hL hpay)
#print axioms charge_sum_v50
end Frankl78
