module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt b966a8211ac3; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   RiemannHypothesis.LiCriterionRHS
--   RiemannHypothesis.lambda
--   RiemannHypothesis.nontrivialPosZeros

theorem RiemannHypothesis.li_criterion_rhs_of_RH :
    RiemannHypothesis → RiemannHypothesis.LiCriterionRHS := by
  sorry

theorem RiemannHypothesis.li_criterion_forward :
    RiemannHypothesis → ∀ n > 0, 0 < RiemannHypothesis.lambda n := by
  sorry

theorem RiemannHypothesis.summable_lambda_summand_of_RH :
    RiemannHypothesis →
      ∀ (n : ℕ), Summable fun ρ => 2 * (1 - (1 - 1 / ↑ρ) ^ n).re := by
  sorry

theorem RiemannHypothesis.exists_nontrivialPosZeros_norm_gt :
    ∀ (R : ℝ), ∃ ρ ∈ RiemannHypothesis.nontrivialPosZeros, R < ‖ρ‖ := by
  sorry

theorem RiemannHypothesis.summable_inv_sq_nontrivialPosZeros :
    Summable fun ρ => ‖↑ρ‖⁻¹ ^ 2 := by
  sorry

end