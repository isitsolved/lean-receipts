import Frankl78.FourFCV49
import Frankl78.MatchingSource

/-! On four varying points, rows in the empty common-coordinate fibre are
limited to the empty set, at most two triples and the whole varying set.
All other lower rows are selected, full-trace, or proper unselected. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
theorem root_four_variable_budget_v49 (R : Root F) (hd : R.d=4) (t : ℕ)
    (ht : R.h+R.j+R.g+t=R.k+1) :
    2*R.k+1 ≤ R.h+R.j+R.g+R.j*t+4 := by
  let J := rootCommon F R.z
  let V := rootVarying F R.z
  let A := lower F R.z
  let C := (crownTriplesV22 F).filter (fun T => T ⊆ V)
  let G := fullTrace A J
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember R.z J
  let S := selected J Q
  let P := properUnselected A J Q
  have hc : ∀ q∈J, q≠R.z ∧ ∀ T∈upper F R.z, q∈T := by
    intro q hq
    exact ⟨(root_common_mem.mp hq).1,(root_common_mem.mp hq).2.2⟩
  have hbudget : ∀ q∈J, freq P q≤t := by
    intro q hq
    have h := actual_common_trace_budget R.minimal.1 R.supportMinimal R.zActive R.k R.size J hc Q hQ hq
    change R.h+R.j+R.g+freq P q≤R.k+1 at h
    omega
  have hp : P.card ≤ R.j*t := source_unselected_count_v23 hbudget
  have hv : V.card = 4 := hd
  have hC : C.card ≤ 2 := no_three_in_four_v49 R hv
  have hS : S.card ≤ R.j := Finset.card_image_le
  have hG : G.card = R.g := rfl
  have hsub : A ⊆ ((G ∪ S) ∪ P) ∪ insert ∅ (insert V C) := by
    intro T htA
    by_cases hJ : J ⊆ T
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htA,hJ⟩)))
    by_cases hs : T ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hs))
    by_cases hne : (T ∩ J).Nonempty
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨htA,hne,hJ,hs⟩))
    apply Finset.mem_union_right
    obtain ⟨hf,hz⟩ := Finset.mem_filter.mp htA
    have htv : T ⊆ V := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
        ⟨fun e => hz (e ▸ hx),crown_member_ground hf hx⟩,?_⟩
      exact fun hj => hne ⟨x,Finset.mem_inter.mpr ⟨hx,hj⟩⟩
    by_cases h0 : T = ∅
    · exact Finset.mem_insert.mpr (Or.inl h0)
    apply Finset.mem_insert.mpr
    right
    apply Finset.mem_insert.mpr
    by_cases h3 : T.card=3
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hf,h3⟩,htv⟩)
    have hmin := root_nonempty_rank_three R hf h0
    exact Or.inl (Finset.eq_of_subset_of_card_le htv (by omega))
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (G ∪ S) P
  have h3 := Finset.card_union_le G S
  have h4 := Finset.card_insert_le (∅ : Finset α) (insert V C)
  have h5 := Finset.card_insert_le V C
  have hl : A.card + R.h = 2*R.k+1 := root_lower_card R
  omega

theorem root_not_four_six_27_v49 (R : Root F) (hd : R.d=4) (hj : R.j=6)
    (hh : R.h=13) (hk : R.k=27) : False := by
  obtain ⟨t,ht⟩ := root_common_slack R (by omega)
  have hg := root_g_ge_five R
  have h := root_four_variable_budget_v49 R hd t ht
  rw [hj] at h
  omega

#print axioms root_four_variable_budget_v49
#print axioms root_not_four_six_27_v49
end Frankl78
