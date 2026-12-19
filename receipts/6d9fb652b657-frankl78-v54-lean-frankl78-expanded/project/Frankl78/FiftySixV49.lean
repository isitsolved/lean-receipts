import Frankl78.TenTransferV49
import Frankl78.DimensionNineV49
import Frankl78.FourVariableV49

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
theorem root_k_ge_28_v49 (R : Root F) : 28≤R.k := by
  have hn := root_ge_ten_v49 R
  by_cases he : (activeGround F).card=10
  · have := root_ten_k_v49 R he
    omega
  have eq := root_n_identity R
  have hh := root_h_bounds R
  have h13 := root_min_frequency R
  have h5 := root_near_saturation_v13 R
  have h9 := root_nine_v49 R
  by_cases hj : R.j=0
  · have := h9 (by omega)
    omega
  have hg := root_g_ge_five R
  obtain ⟨t,ht⟩ := root_common_slack R (by omega)
  by_cases h1 : R.j=1
  · have := h9 (by omega)
    omega
  have h2 := root_slack_two R t (by omega) ht
  by_cases h4 : 4≤R.j
  · have ht4 := root_slack_four_v16 R t h4 ht
    by_cases hd : 5≤R.d
    · have := h5 hd
      omega
    by_contra! hk
    exact root_not_four_six_27_v49 R (by omega) (by omega) (by omega) (by omega)
  · have := h5 (by omega)
    omega

/-- No terminal hypotheses are needed. -/
theorem frankl_at_most_56_v49 (hU : UC F) (hN : HasNonemptyMember F)
    (hc : F.card ≤ 56) : HalfPoint F := by
  classical
  apply half_of_not_strict hU hN
  intro hs
  obtain ⟨G,hM,hSupp,he,h78⟩ := exists_normalized_minimum
    (show ∃ G : Family α, StrictCounterexample G ∧ G.card ≤ 78 from ⟨F,hs,by omega⟩)
  have hle : G.card ≤ F.card := by
    by_contra! h
    exact hM.2 F h hs
  obtain ⟨k,hk,hk38,hm⟩ := normalized_odd_parameter hM he h78
  obtain ⟨z,hz,hmin⟩ := exists_least_active hM.1.2.1
  let R : Root G := ⟨hM,hSupp,he,k,hk,hk38,hm,z,hz,hmin⟩
  have hk28 : 28 ≤ k := root_k_ge_28_v49 R
  omega

#print axioms root_k_ge_28_v49
#print axioms frankl_at_most_56_v49
end Frankl78
