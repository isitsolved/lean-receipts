import Frankl78.SixtySixV51
import Frankl78.TenAllV51
import Frankl78.Low67V51
import Frankl78.SixSeven67V51
import Frankl78.Eight67V51
import Frankl78.Actual67V51
import Frankl78.Ordinary67V51
import Frankl78.TwelveMatchingV51

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

theorem root_twelve_69_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hk : R.k≤34) (hspan : R.k≤R.h+8) : False := by
  have hlo := root_k_ge_33_v51 R
  by_cases h : R.k≤R.h+4
  · exact root_twelve_ordinary_69_v51 R hn h hlo hk
  exact root_twelve_matching_v51 R hn hlo hk hspan (by omega)

theorem root_no_67_v51 (R : Root F) (hk : R.k=33) : False := by
  have hn := root_ge_eleven_v51 R
  have hd := root_no_low_67_v51 R hn hk
  have he := root_n_identity R
  have hh := root_near_saturation_v13 R (by omega)
  have h9 := root_nine_v49 R
  have hhi := root_h_bounds R
  have h11 := root_eleven_67_v51 R
  by_cases hz : R.j=0
  · have := h9 (by omega)
    by_cases hn11 : (activeGround F).card=11
    · have := h11 hn11 hk
      omega
    by_cases hn12 : (activeGround F).card=12
    · exact root_twelve_69_v51 R hn12 (by omega) (by omega)
    exact root_thirteen_67_v51 R (by omega) (by omega) hk
  obtain ⟨t,hs⟩ := root_common_slack R (by omega)
  have hg := root_g_ge_five R
  have hj : 2≤R.j := by
    by_contra! h
    have := h9 (by omega)
    by_cases hn11 : (activeGround F).card=11
    · have := h11 hn11 hk
      omega
    exact root_twelve_69_v51 R (by omega) (by omega) (by omega)
  have hm : R.h≤24 := by
    by_contra! h
    have h1 := (root_matching_v24 R (by omega)).2.1 R.z R.zActive
    rw [source_common_eq_v23 R.zActive] at h1
    change R.j≤1 at h1
    omega
  have ht2 := root_slack_two R t hj hs
  have ht4 : 4≤R.j → 4≤t := fun h=>root_slack_four_v16 R t h hs
  by_cases h67 : R.d≤7
  · exact root_six_seven_67_v51 R hk (by omega) (by omega)
  have h8 : R.d=8 := by
    by_contra! h
    have := h9 (by omega)
    omega
  exact root_no_eight_67_v51 R hk (by omega) h8 (by omega) hm (by omega)

theorem root_k_ge_34_v51 (R : Root F) : 34≤R.k := by
  have := root_k_ge_33_v51 R
  by_contra! h
  exact root_no_67_v51 R (by omega)

theorem frankl_at_most_68_v51 (hu : UC F) (hne : HasNonemptyMember F) (hc : F.card≤68) :
    HalfPoint F :=
  bounded_transfer_v50 68 (by decide) (fun _ R=>by have := root_k_ge_34_v51 R; omega) hu hne hc

theorem target78_on_ten_v51 [Fintype α] (hn : Fintype.card α ≤ 10) : Target78 α := by
  apply target78_iff_no_root.mpr
  intro G R
  have h := root_ge_eleven_v51 R
  have h' := Finset.card_le_univ (activeGround G)
  omega

theorem frankl78_at_most_ten_v51 (hU : UC F) (hN : HasNonemptyMember F)
    (h78 : F.card ≤ 78) (hn : (activeGround F).card ≤ 10) : HalfPoint F :=
  half_on_support_v48 hU hN h78 (target78_on_ten_v51 (by simpa using hn))

#print axioms root_no_67_v51
#print axioms root_k_ge_34_v51
#print axioms frankl_at_most_68_v51
#print axioms frankl78_at_most_ten_v51
end Frankl78
