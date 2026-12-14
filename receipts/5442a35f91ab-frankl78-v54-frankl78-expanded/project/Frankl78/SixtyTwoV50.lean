import Frankl78.SixtyV50
import Frankl78.NoSevenThreeV50
import Frankl78.NoSixFourV50
import Frankl78.TenNearV50
import Frankl78.TwelveJointV50

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem root_k_ge_31_v50 (R : Root F) : 31≤R.k := by
  have hk := root_k_ge_30_v50 R
  by_contra! h
  have h10 := root_ge_ten_v49 R
  have ht := root_ten_32_v50 R
  have hn : 11≤(activeGround F).card := by omega
  rcases root_small_30_residual_v50 R (by omega) hn with ⟨_,h12,hspan⟩|⟨he,_,hj⟩
  · have h11 := (ordinary_tight_v50 R (by omega)).2
    exact root_twelve_joint_v50 R (by omega) (by omega) (by omega)
  rcases hj with ⟨h3,hd,hh,hh',hg⟩|⟨h4,hd,hh,hg⟩
  · exact root_no_seven_three_v50 R he h3 hd hh hh' hg
  exact root_no_six_four_v50 R he h4 hd hh hg

/-- Any finite union-closed family with a nonempty member, irrespective of
the ambient ground type. The bound refers to the number of member sets. -/
theorem frankl_at_most_62_v50 (hu : UC F) (hne : HasNonemptyMember F) (hc : F.card≤62) :
    HalfPoint F := bounded_transfer_v50 62 (by decide)
      (fun _ R=>by have := root_k_ge_31_v50 R; omega) hu hne hc
#print axioms root_k_ge_31_v50
#print axioms frankl_at_most_62_v50
end Frankl78
