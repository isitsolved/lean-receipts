import Frankl78.MainV53
import Frankl78.Small77V54
import Frankl78.TenTwo77V54
import Frankl78.TenThreeGapV53
import Frankl78.Eight77V54
import Frankl78.SixSeven77V54
import Frankl78.Nine77V54

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

/-- The last normalized odd size. The minimum-frequency column splits the proof
by the number of varying coordinates, then by the common coordinates. -/
theorem root_no_77_v54 (R : Root F) (hk : R.k=38) : False := by
  have hn := root_ge_eleven_v51 R
  have he := root_n_identity R
  have hlow := root_no_low_77_v52 R hn R.kBound
  have hhi := common_span_all_v53 R (by omega)
  by_cases h67 : R.d≤7
  · exact root_six_seven_77_v54 R hk (by omega) (by omega)
  by_cases h8 : R.d=8
  · exact root_no_eight_77_v54 R hk h8 (by omega) (by omega)
  have hd9 : 9≤R.d := by omega
  have hh := root_nine_v49 R hd9
  by_cases hj1 : R.j≤1
  · exact root_small_77_v54 R hk hd9 hj1
  by_cases h9 : R.d=9
  · exact root_no_nine_77_v54 R hk h9 (by omega) (by omega)
  have hd10 : R.d=10 := by omega
  by_cases hj2 : R.j=2
  · exact root_ten_two_v54 R hk hd10 hj2 (by omega) (root_thirteen_succ_77_v54 R hk hd10 hj2)
  obtain ⟨t,ht⟩ := root_common_slack R (by omega)
  have hg := root_g_ge_five R
  have h4 : 4≤R.j → 4≤t := fun h=>root_slack_four_v16 R t h ht
  have hj3 : R.j=3 := by omega
  by_cases h28 : R.h=28
  · exact root_ten_three_gap10_v53 R hk hd10 hj3 h28
  exact root_ten_three_v53 R (by omega) hd10 hj3 (by omega)

/-- Discharges the exact residual proposition from V53. -/
theorem remaining_closed_v54 : RemainingV53 α := by
  intro G R hk
  exact False.elim (root_no_77_v54 R hk)

theorem no_root_v54 (R : Root F) : False :=
  root_no_77_v54 R (root_k_eq_38_v53 R)

/-- Frankl's union-closed sets conjecture for at most 78 members. -/
theorem target78_v54 : Target78 α :=
  target78_iff_no_root.mpr fun _ R=>no_root_v54 R

theorem frankl_at_most_78_v54 (hu : UC F) (hne : HasNonemptyMember F) (hc : F.card≤78) :
    HalfPoint F := target78_v54 F hu hne hc

#print axioms root_no_77_v54
#print axioms remaining_closed_v54
#print axioms no_root_v54
#print axioms target78_v54
#print axioms frankl_at_most_78_v54
end Frankl78
