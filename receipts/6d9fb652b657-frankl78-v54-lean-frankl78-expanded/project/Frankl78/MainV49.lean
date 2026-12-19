import Frankl78.MainV48
import Frankl78.RankCountV49
import Frankl78.Boundary57V49
namespace Frankl78
variable {α : Type*} [DecidableEq α]

/-- The boundary implication is required only at k=28. -/
def SmallResidualV49 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (F : Family α) (R : Root F),
    28≤R.k → 10≤(activeGround F).card → (activeGround F).card≤12 →
    ((activeGround F).card=10 → 30≤R.k) →
    (R.k=28 → Pattern57 F) → False

def CommonBoundsV49 {F : Family α} (R : Root F) (t : ℕ) : Prop :=
  28≤R.k ∧ (9≤R.d → 2*R.d+8≤R.h) ∧
  (R.d=4 → 7≤R.j → 2*R.k+1 ≤ R.h+R.j+R.g+(R.j-1)*t+4)

theorem common_bounds_v49 {F : Family α} (R : Root F) (t : ℕ)
    (hs : R.h+R.j+R.g+t=R.k+1) : CommonBoundsV49 R t := by
  refine ⟨root_k_ge_28_v49 R,root_nine_v49 R,?_⟩
  intro hd hj
  have hk := R.kBound
  have hp : 64 ≤ 2^(R.j-1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 6≤R.j-1 by omega)
  exact root_four_variable_strict_v49 R hd (by omega) (by omega) t hs

/-- Six outstanding groups on actual roots. A scalar list does not assert
the existence of any family realizing an entry. -/
structure RemainingV49 (α : Type*) [DecidableEq α] : Prop where
  small : SmallResidualV49 α
  crown : Rank49.CrownResidual α
  two : TwoResidualV48 α
  three : ThreeResidualV49 α
  middle : ∀ (F : Family α) (R : Root F) (t : ℕ),
    MiddleCommonScalar R.k R.j R.d R.h R.g t → CommonBoundsV49 R t → False
  high : ∀ (F : Family α) (R : Root F) (t : ℕ),
    HighCommonScalar R.k R.j R.d R.h R.g t → CommonBoundsV49 R t → False

theorem previous_from_v49 (O : RemainingV49 α) : RemainingV48 α := by
  refine ⟨?_,Rank49.to_previous O.crown,O.two,three_from_keys_v49 O.three,?_,?_⟩
  · intro F R _ _ h12
    exact O.small F R (root_k_ge_28_v49 R) (root_ge_ten_v49 R) h12
      (root_ten_thirty_v49 R) (root_pattern57_v49 R)
  · intro F R t H
    apply O.middle F R t H
    apply common_bounds_v49
    unfold MiddleCommonScalar at H
    omega
  · intro F R t H
    apply O.high F R t H
    apply common_bounds_v49
    unfold HighCommonScalar at H
    omega

theorem target78_from_remaining_v49 (O : RemainingV49 α) : Target78 α :=
  target78_from_remaining_v48 (previous_from_v49 O)

theorem target78_iff_remaining_v49 : Target78 α ↔ RemainingV49 α := by
  refine ⟨?_,target78_from_remaining_v49⟩
  intro h
  have hno := target78_iff_no_root.mp h
  constructor <;> intro F R <;> exact False.elim (hno F R)

#print axioms previous_from_v49
#print axioms target78_from_remaining_v49
#print axioms target78_iff_remaining_v49
end Frankl78
