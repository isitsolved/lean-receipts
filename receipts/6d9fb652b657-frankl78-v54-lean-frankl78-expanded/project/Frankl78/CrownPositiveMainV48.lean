import Frankl78.CrownPositiveBridgeV27
namespace Frankl78
variable {α : Type*} [DecidableEq α]

/-- Only the single-joint cases that fail both finite inequalities have
to be excluded separately. Every case with two or more joints remains. -/
def CrownPositiveResidualV48 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (F : Family α) (R : Root F),13≤(activeGround F).card → R.j≤1 → 2*R.d+8≤R.h →
    ∀ y∈rootVarying F R.z,(impSuccV23 F y).card=0 →
      (lower F R.z).card≤2*freq (lower F R.z) y → 1≤(crownJointV25 F R.z y).card →
      CrownScalar R.k R.j (activeGround F).card (crownJointV25 F R.z y).card R.h
        (if R.j=0 then 0 else R.g) (freq F y) (crownLeftV25 F R.z y).card
        (crownRightV25 F R.z y).card (crownTailV25 F R.z y).card →
      ((crownJointV25 F R.z y).card≠1 ∨
        (¬RankOneCheckV26 (rootRankOneKeyV26 R y) ∧ ¬RankOneCheckV27 (rootRankOneKeyV26 R y))) → False

theorem crown_positive_from_residual_v48 (O : CrownPositiveResidualV48 α) : CrownPositiveV25 α := by
  intro F R hn hj hl y hy hy0 hhalf hpos H
  apply O F R hn hj hl y hy hy0 hhalf hpos H
  by_cases hr : (crownJointV25 F R.z y).card=1
  · exact Or.inr ⟨root_single_joint_rank_impossible_v26 R hn hj hl hy hy0 hhalf hr,
      root_single_joint_rank_impossible_v27 R hn hj hl hy hy0 hhalf hr⟩
  · exact Or.inl hr

theorem target78_from_rank_obligations_v48 (small : SmallGround12 α)
    (crown : CrownPositiveResidualV48 α) (other : OtherTerminalsV21 α) : Target78 α :=
  target78_from_v25_obligations small (crown_positive_from_residual_v48 crown) other

#print axioms crown_positive_from_residual_v48
#print axioms target78_from_rank_obligations_v48
end Frankl78
