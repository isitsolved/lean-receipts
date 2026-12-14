import Frankl78.SixtyEightV51
import Frankl78.Low69V51
import Frankl78.SixSeven69V51
import Frankl78.Eight69V51
import Frankl78.HighRootsV51
import Frankl78.ElevenMatchingV51
import Frankl78.TwelveDoubleV51

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

theorem common_span_nine_v51 (R : Root F) (hj : 2≤R.j) : R.h+9≤R.k := by
  by_contra! h
  have h1 := (root_matching_v24 R (by omega)).2.1 R.z R.zActive
  rw [source_common_eq_v23 R.zActive] at h1
  change R.j≤1 at h1
  omega

theorem no_ordinary_low_k_v51 (R : Root F) (hk : R.k≤35) (h : R.k≤R.h+4) : False := by
  have hn := root_ge_eleven_v51 R
  have hl := root_k_ge_34_v51 R
  have he := root_n_identity R
  by_cases h11 : (activeGround F).card=11
  · exact root_eleven_matching_v51 R h11 (by omega)
  by_cases h12 : (activeGround F).card=12
  · exact root_twelve_35_v51 R h12 (by omega) hk
  have hj : R.j=0 := by
    by_contra! h'
    obtain ⟨t,ht⟩ := root_common_slack R (by omega)
    have := root_g_ge_five R
    omega
  have := root_nine_v49 R (by omega)
  have := root_h_bounds R
  exact root_high_ordinary_71_v51 R h (by omega) hl hk

theorem root_no_69_v51 (R : Root F) (hk : R.k=34) : False := by
  have hn := root_ge_eleven_v51 R
  have hd := root_no_low_69_v51 R hn hk
  have he := root_n_identity R
  have hhi := root_h_bounds R
  by_cases h67 : R.d≤7
  · exact root_six_seven_69_71_v51 R (by omega) (by omega) (by omega)
  by_cases h8 : R.d=8
  · exact root_no_eight_69_v51 R hk h8 (by omega)
  have hh := root_nine_v49 R (by omega)
  have hj : R.j≤1 := by
    by_contra! h
    have := common_span_nine_v51 R (by omega)
    omega
  by_cases h11 : (activeGround F).card=11
  · exact root_eleven_matching_v51 R h11 (by omega)
  by_cases h12 : (activeGround F).card=12
  · exact root_twelve_35_v51 R h12 (by omega) (by omega)
  exact no_ordinary_low_k_v51 R (by omega) (by omega)

theorem root_k_ge_35_v51 (R : Root F) : 35≤R.k := by
  have := root_k_ge_34_v51 R
  by_contra! h
  exact root_no_69_v51 R (by omega)

theorem frankl_at_most_70_v51 (hu : UC F) (hne : HasNonemptyMember F) (hc : F.card≤70) :
    HalfPoint F :=
  bounded_transfer_v50 70 (by decide) (fun _ R=>by have := root_k_ge_35_v51 R; omega) hu hne hc

#print axioms root_no_69_v51
#print axioms root_k_ge_35_v51
#print axioms frankl_at_most_70_v51
end Frankl78
