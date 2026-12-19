import Frankl78.ElevenNumericV51
import Frankl78.WeightedFibreV51

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 1800000

theorem eleven_triple_column_v51 (R : Root F) (hn : (activeGround F).card=11)
    (hspan : R.k ≤ R.h+8) {C : Family α} (hs : C ⊆ crownTriplesV22 F)
    (A : Finset α) (hA : A∈F) :
    2*(∑ T∈C,cutChargeV51 (actualCrownV23 F) T A) ≤
      elevenTripleV51 (crownPairsActualV24 F).card C.card*(A.card-5) := by
  unfold elevenTripleV51
  split
  next h0 =>
    by_cases h6 : A.card≤6
    · have hp := eleven_pair_count_v51 R hn hspan (C:=C) (r:=3)
        (fun _ h=>Finset.mem_filter.mp (hs h)) A hA
      rw [h0,Nat.zero_min,zero_mul,Nat.le_zero,Finset.card_eq_zero] at hp
      have he : (∑ T∈C,cutChargeV51 (actualCrownV23 F) T A)=0 := by
        apply Finset.sum_eq_zero
        intro T ht
        have h3 := (Finset.mem_filter.mp (hs ht)).2
        have hu := Finset.card_union_le A T
        have hnot : A ∪ T ∉ actualCrownV23 F := by
          intro hm
          have := crown_row_size_v30 R hspan hm
          have hmem : T∈C.filter (fun T=>A∪T∈actualCrownV23 F ∧ (A∪T).card=9) :=
            Finset.mem_filter.mpr ⟨ht,hm,by omega⟩
          rw [hp] at hmem
          simp at hmem
        simp [cutChargeV51,hnot]
      rw [he,mul_zero]
      exact Nat.zero_le _
    have h2 := (disjoint_triple_count_v50 R hs A hA (by omega)).1
    have h : (∑ T∈C,cutChargeV51 (actualCrownV23 F) T A) ≤
        ∑ T∈C, (1 + 3*(if Disjoint A T then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro T _
      unfold cutChargeV51
      split_ifs <;> omega
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
        Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
    rw [Nat.mul_comm (C.card+6)]
    exact Nat.mul_le_mul (by omega) (by omega)
  next _ => exact actual_charge_column_v50 R hn hspan hs A hA

theorem eleven_triple_tangent_v51 (R : Root F) (hn : (activeGround F).card=11)
    (hspan : R.k≤R.h+8) {C : Family α} (hs : C⊆crownTriplesV22 F) (i : ℕ) :
    let G := (F.erase ∅) \ actualCrownV23 F
    21*C.card+5*(2*i+1)*3*C.card ≤ 55*(i*(i+1))+
      elevenTripleV51 (crownPairsActualV24 F).card C.card*(∑ A∈G,(A.card-5)) := by
  let G := (F.erase ∅) \ actualCrownV23 F
  let H := actualResidualV25 F
  have h7 : ∀ A∈actualCrownV23 F, 7≤A.card := by
    intro A hA
    have := crown_row_size_v30 R hspan hA
    omega
  have hf : ∀ x∈activeGround F, freq H x ≤ R.k-11 := by
    intro x hx
    have := root_residual_column_cap_v25 R hspan hx
    unfold H
    omega
  have hw := weighted_sum_v51 R h7
    (fun _ ha _ hd he=>actual_crown_upward_v50 R hspan ha hd he) hs hf i
  have he : G=H.erase ∅ := by
    ext A
    simp [G,H,actualResidualV25,and_assoc,and_left_comm,and_comm]
  have heq : (∑ A∈H,(A.card-5)) = ∑ A∈G,(A.card-5) := by
    rw [he]
    by_cases h0 : (∅ : Finset α)∈H
    · simpa using (Finset.sum_erase_add _ (fun A : Finset α=>A.card-5) h0).symm
    · rw [Finset.erase_eq_of_not_mem h0]
  have hq : 2*(∑ A∈H,∑ T∈C,cutChargeV51 (actualCrownV23 F) T A) ≤
      elevenTripleV51 (crownPairsActualV24 F).card C.card*(∑ A∈G,(A.card-5)) := by
    rw [←heq,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun A ha=>eleven_triple_column_v51 R hn hspan hs A
      (Finset.mem_sdiff.mp ha).1
  have hc := actual_residual_card_v25 R
  have hsize := R.size
  have hk := R.kBound
  have hk' := root_k_ge_32_v50 R
  have hl : (21+(18*(R.k-11)+13))*C.card ≤ 8*H.card*C.card :=
    Nat.mul_le_mul_right _ (by unfold H; omega)
  rw [hn] at hw
  rw [Nat.add_mul] at hl
  dsimp only [H,actualResidualV25,G] at hw hq hl ⊢
  omega

#print axioms eleven_triple_tangent_v51
end Frankl78
