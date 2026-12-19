import Frankl78.ZeroTraceV50
import Frankl78.SevenSmallV50
import Frankl78.LowDimensionV50
import Frankl78.MatchingProjection

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2200000

theorem root_empty_trace_data_v50 (R : Root F) (t : ℕ)
    (ht : R.h+R.j+R.g+t=R.k+1) :
    let J := rootCommon F R.z
    let A := lower F R.z
    let Z := zeroTraceV50 A J
    Z ⊆ F ∧ UC Z ∧ (∅ : Finset α) ∈ Z ∧
    activeGround Z ⊆ rootVarying F R.z ∧
    2*R.k+1 ≤ R.h+R.j+R.g+R.j*t+Z.card := by
  let J := rootCommon F R.z
  let A := lower F R.z
  let Z := zeroTraceV50 A J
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
  have hS : S.card ≤ R.j := Finset.card_image_le
  have hG : G.card = R.g := rfl
  have hsub : A ⊆ ((G ∪ S) ∪ P) ∪ Z := by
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
    exact Finset.mem_filter.mpr ⟨htA, Finset.not_nonempty_iff_eq_empty.mp hne⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (G ∪ S) P
  have h3 := Finset.card_union_le G S
  have hl : A.card + R.h = 2*R.k+1 := root_lower_card R
  have hz : Z ⊆ F := fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  refine ⟨hz,?_,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨R.emptyMember,by simp⟩,by simp⟩,?_,?_⟩
  · intro T hT U hU
    obtain ⟨ha,he⟩ := Finset.mem_filter.mp hT
    obtain ⟨hb,hf⟩ := Finset.mem_filter.mp hU
    exact Finset.mem_filter.mpr ⟨lower_UC R.minimal.1.1 _ _ ha _ hb,
      by rw [Finset.union_inter_distrib_right,he,hf]; simp⟩
  · intro x hx
    obtain ⟨T,hT,hxT⟩ := mem_activeGround.mp hx
    have ht := Finset.mem_filter.mp hT
    have hnot := (Finset.mem_filter.mp ht.1).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
      ⟨fun e => hnot (e ▸ hxT), crown_member_ground (hz hT) hxT⟩,?_⟩
    intro hxj
    have h : x∈T ∩ J := Finset.mem_inter.mpr ⟨hxT,hxj⟩
    have he : T ∩ J = ∅ := ht.2
    rw [he] at h
    simp at h
  · change 2*R.k+1 ≤ R.h+R.j+R.g+R.j*t+Z.card
    omega

/-- The final nonordinary key below k=30 forces too many members
in the common-coordinate empty fibre on seven points. -/
theorem root_no_three_29_v50 (R : Root F) (hk : R.k=29)
    (hj : R.j=3) (hd : R.d=7) (hh : R.h=20) (hg : R.g=5) : False := by
  let A := lower F R.z
  let J := rootCommon F R.z
  let Z := zeroTraceV50 A J
  have ht : R.h+R.j+R.g+2=R.k+1 := by omega
  obtain ⟨hF,hU,h0,hsub,hsize⟩ := root_empty_trace_data_v50 R 2 ht
  have hocc := root_trace_singletons_v50 R (by omega) 2 ht (by decide)
  obtain ⟨u,hu,δ,hδ,hmax,hlo,hhi⟩ :=
    root_residual_offsets R (s:=6) (by decide) (by omega) (by omega)
  have h7 : (activeGround Z).card ≤ 7 := (Finset.card_le_card hsub).trans hd.le
  have hcap : ∀ x∈activeGround Z, freq Z x ≤ 13 := by
    intro x hx
    have he := zero_trace_freq_v50 (lower_UC R.minimal.1.1 R.z) hocc (mem_activeGround.mp hx)
    change freq Z x + 2^R.j ≤ freq (lower F R.z) x + 1 at he
    rw [hj] at he
    have h := hmax x (hsub hx)
    norm_num at he
    omega
  have hc := seven_small_column_v50 R Z hF hU h0 h7 hcap
  change 2*R.k+1 ≤ R.h+R.j+R.g+R.j*2+Z.card at hsize
  omega

theorem root_small_29_v50 (R : Root F) (hk : R.k ≤ 29) :
    (activeGround F).card=11 ∧ R.d=10 ∧ R.j=0 ∧ 28≤R.h ∧ R.k≤R.h+1 := by
  have h10 := root_ge_ten_v49 R
  have hn : 11 ≤ (activeGround F).card := by
    apply Classical.byContradiction
    intro he
    have := root_ten_thirty_v49 R (by omega)
    omega
  have h6 := root_no_small_dimension_v50 R hn (by omega)
  have hnear := root_near_saturation_v13 R (by omega)
  have h9 := root_nine_v49 R
  have eq := root_n_identity R
  have hh := root_h_bounds R
  by_cases hj : R.j=0
  · have := h9 (by omega)
    omega
  have hg := root_g_ge_five R
  obtain ⟨t,ht⟩ := root_common_slack R (by omega)
  by_cases h1 : R.j=1
  · have := h9 (by omega)
    omega
  have ht2 := root_slack_two R t (by omega) ht
  by_cases h4 : 4≤R.j
  · have ht4 := root_slack_four_v16 R t h4 ht
    omega
  exact False.elim (root_no_three_29_v50 R (by omega) (by omega) (by omega) (by omega) (by omega))

theorem root_small_30_residual_v50 (R : Root F) (hk : R.k ≤ 30)
    (hn : 11≤(activeGround F).card) :
    (R.j=0 ∧ (activeGround F).card ≤ 12 ∧ R.k≤R.h+2) ∨
    (R.k=30 ∧ (activeGround F).card=11 ∧
      ((R.j=3 ∧ R.d=7 ∧ 20≤R.h ∧ R.h≤21 ∧ R.h+R.g≤26) ∨
       (R.j=4 ∧ R.d=6 ∧ R.h=18 ∧ R.g=5))) := by
  have h6 := root_no_small_dimension_v50 R hn hk
  have hnear := root_near_saturation_v13 R (by omega)
  have h9 := root_nine_v49 R
  have eq := root_n_identity R
  have hh := root_h_bounds R
  by_cases hj : R.j=0
  · have := h9 (by omega)
    omega
  have he : R.k=30 := by
    by_contra! hk'
    have := root_small_29_v50 R (by omega)
    omega
  have hg := root_g_ge_five R
  obtain ⟨t,ht⟩ := root_common_slack R (by omega)
  by_cases h1 : R.j=1
  · have := h9 (by omega)
    omega
  have ht2 := root_slack_two R t (by omega) ht
  by_cases h4 : 4≤R.j
  · have ht4 := root_slack_four_v16 R t h4 ht
    omega
  by_cases h2 : R.j=2
  · have hc := (root_matching_v24 R (by omega)).2.1 R.z R.zActive
    rw [source_common_eq_v23 R.zActive] at hc
    change R.j≤1 at hc
    omega
  omega

#print axioms root_no_three_29_v50
#print axioms root_small_29_v50
#print axioms root_small_30_residual_v50
end Frankl78
