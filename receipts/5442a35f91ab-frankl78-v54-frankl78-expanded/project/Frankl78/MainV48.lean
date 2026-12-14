import Frankl78.TargetV20Checked
import Frankl78.FiftyV48
import Frankl78.CrownZero
import Frankl78.CrownScreenV48
import Frankl78.TwoCommonRootV48

/-! V48. The six outstanding branches on actual normalized roots.
No historical search status is an assumption of any declaration here. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α]

def SmallResidualV48 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (F : Family α) (R : Root F),
    25 ≤ R.k → 9 ≤ (activeGround F).card → (activeGround F).card ≤ 12 → False

structure RemainingV48 (α : Type*) [DecidableEq α] : Prop where
  small : SmallResidualV48 α
  crown : CrownDomain48.ScreenResidual α
  two : TwoResidualV48 α
  three : ThreeResidualV48 α
  middle : ∀ (F : Family α) (R : Root F) (t : ℕ),
    MiddleCommonScalar R.k R.j R.d R.h R.g t → False
  high : ∀ (F : Family α) (R : Root F) (t : ℕ),
    HighCommonScalar R.k R.j R.d R.h R.g t → False

theorem target78_from_v21_obligations (small : SmallGround12 α)
    (crown : CrownResidualV21 α) (other : OtherTerminalsV21 α) : Target78 α :=
  target78_from_v20_obligations small
    ⟨crown_from_residual_v21 crown,other.two,other.three,other.middle,other.high⟩

theorem target78_from_remaining_v48 (O : RemainingV48 α) : Target78 α := by
  classical
  apply target78_iff_no_root.mpr
  intro F R
  have E : MasterTerminalObligations α := terminals_from_v48
    ⟨crown_from_positive_v25 (CrownDomain48.positive_of_screen O.crown),two_from_keys_v48 O.two,O.three,O.middle,O.high⟩
  have hn13 : 13 ≤ (activeGround F).card := by
    by_contra! h
    exact O.small F R (root_k_ge_25_v48 R) (root_ge_nine_v48 R) (by omega)
  have hnEq := root_n_identity R
  have hk := R.kBound
  by_cases h01 : R.j ≤ 1
  · have hd : 10 ≤ R.d := by omega
    exact E.crown F R hn13 h01 (root_large_dimension_checked_v48 R hd)
  have hj2 : 2 ≤ R.j := by omega
  obtain ⟨t,ht⟩ := root_common_slack R (by omega)
  have hslack : ActualSlack R t := ht
  have hg := root_g_ge_five R
  have hpar := root_parity_bound R
  have hp := root_strict_power_bound R
  have hlarge := root_large_dimension_checked_v48 R
  have hnear := root_near_saturation_v13 R
  have ht2 := root_slack_two R t hj2 ht
  by_cases he2 : R.j=2
  · have hd : 10 ≤ R.d := by omega
    exact E.two F R t he2 ⟨hk,hd,hlarge hd,hg,ht2,by omega⟩ hslack
  by_cases he3 : R.j=3
  · have hd : 9 ≤ R.d := by omega
    exact E.three F R t he3 ⟨hk,hd,hpar.1,hp,hpar.2,hlarge,hg,by omega⟩ ht2
  have hj4 : 4 ≤ R.j := by omega
  have h13 := root_min_frequency R
  have ht4 := root_slack_four_v16 R t hj4 hslack
  by_cases hj6 : R.j ≤ 6
  · exact E.middle F R t ⟨hk,hj4,hj6,by omega,h13,hpar.1,hp,hpar.2,hnear,hlarge,hg,ht4,ht⟩
  have hj7 : 7 ≤ R.j := by omega
  have ht5 := root_slack_five_v17 R t hj7 hslack
  exact E.high F R t ⟨hk,hj7,by omega,h13,hpar.1,hp,hpar.2,hnear,hlarge,hg,ht5,ht⟩

#print axioms target78_from_v21_obligations
#print axioms target78_from_remaining_v48
end Frankl78
