import Frankl78.ThirteenPentV51
import Frankl78.ThirteenNumericV51
import Frankl78.ThirteenQuadV51
import Frankl78.ThirteenTripleV51

/-! Thirteen active points and 71 members. Loss of four incidences in the
actual residual forces at least 36 pentads, contradicting their weighted
intersection estimate. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2500000

theorem root_thirteen_loss_v51 (R : Root F) (hn : (activeGround F).card=13)
    (hspan : R.k≤R.h+8) (hk : R.k=35)
    (h5 : R.h+5≤R.k ∨ 1≤(crownPairsActualV24 F).card) : False := by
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
  have hcard : B.card = 14 := by rw [show B.card=_ from root_actual_crown_card_v23 R,hn]
  obtain ⟨hs,he,hle,ht⟩ := cut_triple_v49 R B hb
  have hz : (∑ A∈B,highFeeV49 A)=0 := by
    apply Finset.sum_eq_zero
    intro A ha
    have := h9 A ha
    unfold highFeeV49
    split <;> omega
  rw [hz,add_zero] at ht
  have hi := min_loss_v50 R
  have hm := matching_loss_v50 R hspan
  rw [hn] at hi hm
  change 5*13^2 + crownRankSum F ≤ 13*R.k+5*crownRankSum B at hm
  have hv := root_residual_sum_budget_v25 R hspan (fun _ => 0)
    (fun _ hx => by simpa using root_residual_column_cap_v25 R hspan hx)
  have hsum : crownRankSum (actualResidualV25 F)+crownRankSum B=crownRankSum F :=
    Finset.sum_sdiff (f:=Finset.card) (root_actual_crown_subset_v23 R)
  rw [hn] at hv
  have hcap : (∑ A∈G,(A.card-4)) ≤ 7*(G.filter (fun A=>5≤A.card)).card := by
    have hv : (∑ A∈G,(A.card-4)) ≤ ∑ A∈G, 7*(if 5≤A.card then 1 else 0) := by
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
  have hL : L ⊆ crownTriplesV22 F := by
    intro T ht'
    obtain ⟨hmem,h3⟩ := Finset.mem_filter.mp ht'
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem).1).2,h3⟩
  unfold B at hs he hcard hm hsum
  apply thirteen_pent_v51 R hn hk hspan
  refine thirteen_numeric_v51 _ _ _ _ (by omega) (by omega) hle hcap ht ?_ ?_
  · intro i
    have htr := matching_triple_tangent_v51 R (by omega) (by omega) hspan hL
      (L:=47) (by omega) (actual_charge_column_thirteen_v51 R hn hspan hL) i
    rw [hn,matching_excess_eq_v51] at htr
    exact htr
  · intro i
    have hq := matching_quad_tangent_v51 R (by omega) (by omega) hspan hC (L:=12) (J:=0)
      (by omega) (p:=1) (M:=30)
      (fun A ha=>by rw [one_mul]; exact thirteen_quad_column_v51 R hn hspan hC A ha) i
    rw [hn,matching_excess_eq_v51] at hq
    exact hq

theorem root_thirteen_35_v51 (R : Root F) (hn : (activeGround F).card=13)
    (hspan : R.k≤R.h+8) (hk : R.k=35) (h5 : R.h+5≤R.k) : False :=
  root_thirteen_loss_v51 R hn hspan hk (Or.inl h5)

#print axioms root_thirteen_loss_v51
#print axioms root_thirteen_35_v51
end Frankl78
