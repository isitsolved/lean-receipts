import Frankl78.ElevenGapBudgetV51
import Frankl78.ElevenGapNumericV51

/-! At span nine the absence rows alone suffice provided no vertex has
two predecessors. Other sources may have several successors. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2000000

theorem root_eleven_gap_v51 (R : Root F) (hn : (activeGround F).card=11)
    (hk : R.k=35) (hh : R.h=26) (hj : R.j=1)
    (hpred : ∀ v, (impPredV23 F v).card≤1) : False := by
  let B := actualCrownV23 F
  let G := (F.erase ∅) \ B
  have h9 : ∀ A∈B, 9≤A.card := by
    intro A hA
    rcases Finset.mem_insert.mp hA with he|hi
    · rw [he]; omega
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
    have hm : (missingV23 F v).card ≤ 2 := (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (hpred v) 1)
    have hd := Finset.card_sdiff_add_card_eq_card (missing_subset_ground_v23 hv)
    unfold absenceV23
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
  obtain ⟨hf,hi⟩ := gap_source_budget_v51 R hn hk hh hj
  have hsum : crownRankSum (actualResidualV25 F)+crownRankSum B=crownRankSum F :=
    Finset.sum_sdiff (f:=Finset.card) (root_actual_crown_subset_v23 R)
  obtain ⟨hq,hq'⟩ := root_quad_cut_v49 R B hb h9
  have hm : 1≤(crownSourcesV25 F).card := Finset.card_pos.mpr
    ⟨R.z,(root_source_marked_v25 R).mpr (by omega)⟩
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
  let L := crownTriplesV22 G
  have hL : L ⊆ crownTriplesV22 F := by
    intro T ht'
    obtain ⟨hmem,h3⟩ := Finset.mem_filter.mp ht'
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem).1).2,h3⟩
  refine gap_numeric_v51 _ _ _ _ _ hm (by omega) (by omega) hle hcap ht hq hq' ?_
  intro i
  have hv := gap_charge_v51 R hn hk hj h9 hf hL i
  rw [matching_excess_eq_v51] at hv
  exact hv

#print axioms root_eleven_gap_v51
end Frankl78
