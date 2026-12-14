import Frankl78.ThreeHitMain
import Frankl78.ThreeCommonRootV48
import Frankl78.MasterScalar

/-! V48. Master terminal reduction using the verified three-hit theorem. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α]

/-- Unconditional in the sense that the support, near-saturation and
pattern arguments are derived. This is a necessary condition on a Root,
not the exclusion of all possible roots. -/
theorem root_nine_checked_v48 {F : Family α} (R : Root F) (hd : 9≤R.d) :
    2*R.d+7 ≤ R.h ∧ (R.h=2*R.d+7 → TwoOffsetWitnessV48 R) :=
  root_nine_frontier_v48 R three_hit_support_direct_v20 hd

/-- Same ThreeCommonScalar predicate as in the existing terminal. -/
theorem root_three_keys_v48 {F : Family α} (R : Root F) (t : ℕ)
    (H : ThreeCommonScalar R.k R.d R.h R.g t) (ht : 2≤t) :
    (R.d,R.h,R.g,t) ∈ ThreeV48.keys 25 ∧ R.k=R.h+R.g+t+2 ∧
    (R.h=25 → TwoOffsetWitnessV48 R) := by
  have hf := root_nine_checked_v48 R H.2.1
  obtain ⟨hk,he⟩ := ThreeV48.refine_scalar
    (show ThreeV48.Scalar R.k R.d R.h R.g t from H) ht (by omega) (by omega)
  exact ⟨hk,he,fun hh => hf.2 (by have hd := H.2.1; omega)⟩

/-- Only the j=3 branch is replaced. All other master obligations are
preserved verbatim. -/
structure TerminalV48 (α : Type*) [DecidableEq α] : Prop where
  crown : ∀ (F : Family α) (R : Root F),
    13 ≤ (activeGround F).card → R.j ≤ 1 → 2*R.d+8 ≤ R.h → False
  two : ∀ (F : Family α) (R : Root F) (t : ℕ),
    R.j=2 → TwoCommonScalar R.k R.d R.h R.g t → ActualSlack R t → False
  three : ThreeResidualV48 α
  middle : ∀ (F : Family α) (R : Root F) (t : ℕ),
    MiddleCommonScalar R.k R.j R.d R.h R.g t → False
  high : ∀ (F : Family α) (R : Root F) (t : ℕ),
    HighCommonScalar R.k R.j R.d R.h R.g t → False

theorem terminals_from_v48 (E : TerminalV48 α) : MasterTerminalObligations α := by
  refine ⟨E.crown,E.two,?_,E.middle,E.high⟩
  intro F R t hj H ht
  obtain ⟨hk,he,hw⟩ := root_three_keys_v48 R t H ht
  exact E.three F R t hj hk he hw

theorem target78_from_three_reduction_v48
    (S : MasterStructuralObligations α) (E : TerminalV48 α) : Target78 α :=
  target78_of_refined_obligations S (terminals_from_v48 E)

#print axioms root_nine_checked_v48
#print axioms root_three_keys_v48
#print axioms terminals_from_v48
#print axioms target78_from_three_reduction_v48
end Frankl78
