import Frankl78.MainV49
import Frankl78.MultipleJointV50
import Frankl78.Actual65V50
import Frankl78.SixtyFourV50
namespace Frankl78
variable {α : Type*} [DecidableEq α]

/-- All lower bounds are on normalized roots. All roots of size at most 64
have already been excluded in SixtyFourV50. -/
def SmallResidualV50 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (F : Family α) (R : Root F),
    32≤R.k → 10≤(activeGround F).card → (activeGround F).card≤12 →
    ((activeGround F).card=11 → R.k=32 → R.h≤23) →
    (R.k≤R.h+4 →
      ((activeGround F).card=10 → 38≤R.k) ∧
      ((activeGround F).card=11 → 34≤R.k) ∧
      ((activeGround F).card=12 → 33≤R.k)) → False

def CommonBoundsV50 {F : Family α} (R : Root F) (t : ℕ) : Prop :=
  CommonBoundsV49 R t ∧ 32≤R.k ∧
    (R.d=6 → 4≤R.j → R.j≤6 → R.g=5 → t≠4) ∧
    (R.d=4 ∨ R.d=5 → t≤7 →
      2*(2*R.k+1) ≤ 2*(R.h+R.j+R.g+(if R.d=4 then 4 else 12)) + R.j*t + 3*t)

theorem common_bounds_v50 {F : Family α} (R : Root F) (t : ℕ)
    (_hn : 13≤R.d+R.j+1) (hs : R.h+R.j+R.g+t=R.k+1)
    (hb : CommonBoundsV49 R t) : CommonBoundsV50 R t := by
  refine ⟨hb,?_,?_,fun hd h7=>root_low_empty_budget_v50 R hd t hs h7⟩
  · exact root_k_ge_32_v50 R
  · intro hd hj hj' hg ht
    exact root_six_tight_v50 R hd hj hj' hg (by omega)

structure RemainingV50 (α : Type*) [DecidableEq α] : Prop where
  small : SmallResidualV50 α
  crown : MultipleJointResidualV50 α
  two : TwoResidualV48 α
  three : ThreeResidualV49 α
  middle : ∀ (F : Family α) (R : Root F) (t : ℕ),
    MiddleCommonScalar R.k R.j R.d R.h R.g t → CommonBoundsV50 R t → False
  high : ∀ (F : Family α) (R : Root F) (t : ℕ),
    HighCommonScalar R.k R.j R.d R.h R.g t → CommonBoundsV50 R t → False

theorem previous_from_v50 (O : RemainingV50 α) : RemainingV49 α := by
  refine ⟨?_,multi_to_previous_v50 O.crown,O.two,O.three,?_,?_⟩
  · intro F R _ h10 h12 _ _
    apply O.small F R (root_k_ge_32_v50 R) h10 h12 (root_eleven_65_v50 R)
    intro hspan
    obtain ⟨ht,hu⟩ := ordinary_tight_v50 R hspan
    refine ⟨ht,hu,?_⟩
    intro hn
    by_contra! h
    exact root_twelve_joint_v50 R hn hspan (by omega)
  · intro F R t H hb
    apply O.middle F R t H
    unfold MiddleCommonScalar at H
    exact common_bounds_v50 R t (by omega) (by omega) hb
  · intro F R t H hb
    apply O.high F R t H
    unfold HighCommonScalar at H
    exact common_bounds_v50 R t (by omega) (by omega) hb

theorem target78_from_remaining_v50 (O : RemainingV50 α) : Target78 α :=
  target78_from_remaining_v49 (previous_from_v50 O)

theorem target78_iff_remaining_v50 : Target78 α ↔ RemainingV50 α := by
  refine ⟨?_,target78_from_remaining_v50⟩
  intro h
  have hno := target78_iff_no_root.mp h
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro F R <;> exact False.elim (hno F R)

#print axioms previous_from_v50
#print axioms target78_from_remaining_v50
#print axioms target78_iff_remaining_v50
end Frankl78
