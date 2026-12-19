import Frankl78.ElevenTripleV51
import Frankl78.ElevenTangentV51

/-! On eleven active points a normalized root cannot have span at most
eight. The proof treats ordinary and nonordinary crowns together and
requires no extra hypotheses on the root parameter k. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2000000

theorem root_eleven_matching_v51 (R : Root F) (hn : (activeGround F).card=11)
    (hspan : R.k≤R.h+8) : False := by
  let B := actualCrownV23 F
  let G := (F.erase ∅) \ B
  let C := G.filter (fun A=>A.card=4)
  have h9 : ∀ A∈B, 9≤A.card := by
    intro A hA
    have := crown_row_size_v30 R hspan hA
    omega
  have hb : B ⊆ F.erase ∅ := by
    intro A hA
    refine Finset.mem_erase.mpr ⟨?_,root_actual_crown_subset_v23 R hA⟩
    exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by have := h9 A hA; omega))
  have hcard : B.card = 12 := by rw [show B.card=_ from root_actual_crown_card_v23 R,hn]
  obtain ⟨hs,he,hle,ht⟩ := cut_triple_v49 R B hb
  have hz : (∑ A∈B,highFeeV49 A)=0 := by
    apply Finset.sum_eq_zero
    intro A ha
    have := h9 A ha
    unfold highFeeV49
    split <;> omega
  rw [hz,add_zero] at ht
  have hi := root_residual_sum_budget_v25 R hspan (fun _ => 0)
    (fun _ hx => by simpa using root_residual_column_cap_v25 R hspan hx)
  have hsum : crownRankSum (actualResidualV25 F)+crownRankSum B=crownRankSum F :=
    Finset.sum_sdiff (f:=Finset.card) (root_actual_crown_subset_v23 R)
  rw [hn] at hi
  have hk := root_k_ge_32_v50 R
  have hd : (∑ A∈G,(A.card-5)) =
      (∑ A∈G,(A.card-4))-(G.filter (fun A=>5≤A.card)).card := by
    have hh : (∑ A∈G, ((A.card-5) + (if 5≤A.card then 1 else 0))) =
        ∑ A∈G,(A.card-4) := by
      apply Finset.sum_congr rfl
      intro A _
      split <;> omega
    rw [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at hh
    omega
  have hcap : (∑ A∈G,(A.card-4)) ≤ 5*(G.filter (fun A=>5≤A.card)).card := by
    have hv : (∑ A∈G,(A.card-4)) ≤ ∑ A∈G, 5*(if 5≤A.card then 1 else 0) := by
      apply Finset.sum_le_sum
      intro A ha
      obtain ⟨hf,hb'⟩ := Finset.mem_sdiff.mp ha
      have hm' := actual_residual_rank_v50 R (A:=A)
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hf).2,hb'⟩)
      split <;> omega
    rw [← Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at hv
    exact hv
  have hC : ∀ T∈C,T∈F ∧ T.card=4 := by
    intro T ht'
    obtain ⟨hmem,h4⟩ := Finset.mem_filter.mp ht'
    exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem).1).2,h4⟩
  let L := crownTriplesV22 G
  let S := (crownPairsActualV24 F).card
  have hL : L ⊆ crownTriplesV22 F := by
    intro T ht'
    obtain ⟨hmem,h3⟩ := Finset.mem_filter.mp ht'
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem).1).2,h3⟩
  refine eleven_numeric_v51 R.k _ _ _ _ (crownPairsActualV24 F).card R.kBound
    (by omega) (by omega) hle hcap ht ?_ ?_
  · intro i
    have htr := eleven_triple_tangent_v51 R hn hspan hL i
    change 21*L.card+5*(2*i+1)*3*L.card ≤ 55*(i*(i+1))+
      elevenTripleV51 S L.card*(∑ A∈G,(A.card-5)) at htr
    rw [hd] at htr
    exact htr
  · intro i
    have hq := eleven_quad_tangent_v51 R hn hspan hC i
    change 2*(2*i+1)*4*C.card ≤ (24+5*L.card)*C.card+22*(i*(i+1))+
      (elevenBaseV51 S*(G.filter (fun A=>5≤A.card)).card+
        elevenSlopeV51 S*(∑ A∈G,(A.card-5))) at hq
    rw [hd] at hq
    exact hq

#print axioms root_eleven_matching_v51
end Frankl78
