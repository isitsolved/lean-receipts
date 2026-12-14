import Frankl78.TenRootV51
import Frankl78.ThirteenV51
import Frankl78.Low65V51
import Frankl78.Six65V51
import Frankl78.Seven65V51
import Frankl78.Eight65V51

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

theorem root_no_65_v51 (R : Root F) (hk : R.k=32) : False := by
  have hge := root_ge_ten_v49 R
  have hn : 11≤(activeGround F).card := by
    by_contra! h
    exact root_ten_33_v51 R (by omega) hk
  have hd := root_no_low_65_v51 R hn hk
  have he := root_n_identity R
  have hh := root_near_saturation_v13 R (by omega)
  have h9 := root_nine_v49 R
  have hhi := root_h_bounds R
  have h11 := root_eleven_65_v50 R
  by_cases hz : R.j=0
  · have := h9 (by omega)
    by_cases hn11 : (activeGround F).card=11
    · have := h11 hn11 hk
      omega
    by_cases hn12 : (activeGround F).card=12
    · exact root_twelve_joint_v50 R hn12 (by omega) (by omega)
    exact root_thirteen_v51 R (by omega) (by omega) hk
  obtain ⟨t,hs⟩ := root_common_slack R (by omega)
  have hg := root_g_ge_five R
  have hj : 2≤R.j := by
    by_contra! h
    have := h9 (by omega)
    have := h11 (by omega) hk
    omega
  have hm : R.h≤23 := by
    by_contra! h
    have h1 := (root_matching_v24 R (by omega)).2.1 R.z R.zActive
    rw [source_common_eq_v23 R.zActive] at h1
    change R.j≤1 at h1
    omega
  have ht2 := root_slack_two R t hj hs
  have ht4 (h : 4≤R.j) := root_slack_four_v16 R t h hs
  by_cases h6 : R.d=6
  · exact root_no_six_65_v51 R hk h6 (by omega)
  have h34 : 4≤R.j → 4≤t := ht4
  by_cases h7 : R.d=7
  · exact root_no_seven_65_v51 R hk h7 (by omega) (by omega) hm (by omega)
      (by intro h; have := ht4 (by omega); omega)
  exact root_no_eight_65_v51 R hk (by omega) (by omega) (by omega) hm (by omega)

theorem root_k_ge_33_v51 (R : Root F) : 33≤R.k := by
  have := root_k_ge_32_v50 R
  by_contra! h
  exact root_no_65_v51 R (by omega)

theorem frankl_at_most_66_v51 (hu : UC F) (hne : HasNonemptyMember F) (hc : F.card≤66) :
    HalfPoint F :=
  bounded_transfer_v50 66 (by decide) (fun _ R=>by have := root_k_ge_33_v51 R; omega) hu hne hc

#print axioms root_no_65_v51
#print axioms root_k_ge_33_v51
#print axioms frankl_at_most_66_v51
end Frankl78
