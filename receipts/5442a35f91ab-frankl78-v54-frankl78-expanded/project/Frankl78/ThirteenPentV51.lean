import Frankl78.PentWeightV51
import Frankl78.ThirteenPairV51
import Frankl78.MatchingTangentsV51

/-! When at most nine triples and quads remain, there are at least
thirty-six five-element rows. For an exceptional union with a six-set
the matching bound gives at most three possibilities. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2400000

theorem thirteen_pent_column_v51 (R : Root F) (hn : (activeGround F).card=13)
    (hspan : R.k≤R.h+8) {C : Family α} (hs : ∀ T∈C,T∈F ∧ T.card=5)
    (hc : 36≤C.card) (A : Finset α) (hA : A∈F) :
    2*(∑ T∈C,pentCutV51 (actualCrownV23 F) T A) ≤ 9*C.card*(A.card-5) := by
  let B := actualCrownV23 F
  have h11 : ∀ T, A∪T∈B → 11≤(A∪T).card := by
    intro T h
    have := crown_row_size_v30 R hspan h
    omega
  by_cases hsmall : A.card≤5
  · have he : (∑ T∈C,pentCutV51 B T A)=0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h5 := (hs T ht).2
      have hu := Finset.card_union_le A T
      have hnot : A∪T∉B := fun h=>by have := h11 T h; omega
      simp [pentCutV51,hnot]
    rw [show (∑ T∈C,pentCutV51 (actualCrownV23 F) T A)=0 from he,mul_zero]
    exact Nat.zero_le _
  by_cases ha : A.card=6
  · have hp := thirteen_pair_count_v51 R hn hspan hs A hA
    rw [ha] at hp
    change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=11)).card ≤ 3 at hp
    have h : (∑ T∈C,pentCutV51 B T A) ≤
        ∑ T∈C, (if A∪T∈B ∧ (A∪T).card=11 then 9 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro T ht
      have h5 := (hs T ht).2
      have hu := Finset.card_union_le A T
      by_cases hm : A∪T∈B
      · have := h11 T hm
        simp only [pentCutV51,hm,show (A∪T).card=11 by omega, true_and, if_true]
        split_ifs <;> omega
      · simp [pentCutV51,hm]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    change 2*(∑ T∈C,pentCutV51 B T A) ≤ _
    rw [ha,show (6:ℕ)-5=1 from rfl,mul_one]
    omega
  have h : (∑ T∈C,pentCutV51 (actualCrownV23 F) T A) ≤ ∑ _T∈C,(9:ℕ) := by
    apply Finset.sum_le_sum
    intro T _
    unfold pentCutV51
    split_ifs <;> omega
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
  rw [Nat.mul_comm (9*C.card)]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem thirteen_pent_v51 (R : Root F) (hn : (activeGround F).card=13)
    (hk : R.k=35) (hspan : R.k≤R.h+8)
    (hh : let G := (F.erase ∅) \ actualCrownV23 F
          let N := (G.filter (fun A=>5≤A.card)).card
          let E := ∑ A∈G,(A.card-4)
          (crownTriplesV22 G).card+(G.filter (fun A=>A.card=4)).card≤9 ∧
          E-N≤11 ∧ E+36≤2*N) : False := by
  let G := (F.erase ∅) \ actualCrownV23 F
  let C := G.filter (fun A=>A.card=5)
  let H := actualResidualV25 F
  let N := (G.filter (fun A=>5≤A.card)).card
  let E := ∑ A∈G,(A.card-4)
  change (crownTriplesV22 G).card+(G.filter (fun A=>A.card=4)).card≤9 ∧
    E-N≤11 ∧ E+36≤2*N at hh
  have hsmall : (pentSmallV51 H).card≤9 := by
    have hsub : pentSmallV51 H⊆crownTriplesV22 G ∪ G.filter (fun A=>A.card=4) := by
      intro A ha
      obtain ⟨hf,h3⟩ := Finset.mem_filter.mp ha
      obtain ⟨hm,hb⟩ := Finset.mem_sdiff.mp hf
      have hg : A∈G := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
        ⟨by intro he;rw [he,Finset.card_empty] at h3;omega,hm⟩,hb⟩
      rcases h3 with h|h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg,h⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans hh.1)
  have hc : 36≤C.card := by
    have h : (∑ A∈G, 2*(if 5≤A.card then 1 else 0)) ≤
        ∑ A∈G, ((A.card-4)+(if A.card=5 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro A _
      split_ifs <;> omega
    rw [←Finset.mul_sum,Finset.sum_boole,Finset.sum_add_distrib,Finset.sum_boole,
      Nat.cast_id,Nat.cast_id] at h
    change 2*N≤E+C.card at h
    omega
  have hs : ∀ T∈C,T∈F ∧ T.card=5 := by
    intro T ht
    obtain ⟨hm,h5⟩ := Finset.mem_filter.mp ht
    exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h5⟩
  have hcut : ∀ A∈actualCrownV23 F,11≤A.card := by
    intro A ha
    have := crown_row_size_v30 R hspan ha
    omega
  have hf : ∀ x∈activeGround F,freq H x ≤ 22 := by
    intro x hx
    have := root_residual_column_cap_v25 R hspan hx
    unfold H
    omega
  have hw := pent_double_sum_v51 R hcut
    (fun _ ha _ hd he=>actual_crown_upward_v50 R hspan ha hd he) hs hf 12
  have hcard : H.card=57 := by
    have := actual_residual_card_v25 R
    have := R.size
    unfold H
    omega
  have hq : 2*(∑ A∈H,∑ T∈C,pentCutV51 (actualCrownV23 F) T A) ≤ 9*C.card*11 := by
    have hsum : 2*(∑ A∈H,∑ T∈C,pentCutV51 (actualCrownV23 F) T A) ≤
        9*C.card*(∑ A∈H,(A.card-5)) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_le_sum (fun A ha=>thirteen_pent_column_v51 R hn hspan hs hc A
        (Finset.mem_sdiff.mp ha).1)
    apply hsum.trans
    apply Nat.mul_le_mul_left
    rw [show (∑ A∈H,(A.card-5))=E-N from matching_excess_eq_v51 F]
    exact hh.2.1
  have hcap := Nat.mul_le_mul_right C.card
    (show 25*22+4*(pentSmallV51 H).card+3 ≤ 589 by omega)
  change 9*H.card*C.card+2*(2*12+1)*5*C.card ≤
    (25*22+4*(pentSmallV51 H).card+3)*C.card+2*(activeGround F).card*(12*(12+1))+
    (∑ A∈H,∑ T∈C,pentCutV51 (actualCrownV23 F) T A) at hw
  rw [hcard,hn] at hw
  omega

#print axioms thirteen_pent_v51
end Frankl78
