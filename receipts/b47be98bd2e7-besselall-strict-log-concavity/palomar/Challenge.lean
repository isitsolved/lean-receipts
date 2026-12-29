module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt b47be98bd2e7; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   BesselAnswer.A

theorem BesselAnswer.strict_log_concavity :
    ∀ (ν : ℝ),
      -1 / 2 < ν →
        ∀ (N i : ℕ), 1 ≤ i → i < 2 * N → BesselAnswer.A ν N (i - 1) * BesselAnswer.A ν N (i + 1) < BesselAnswer.A ν N i ^ 2 := by
  sorry

theorem BesselAnswer.determinant_bound :
    ∀ (ν : ℝ),
      -1 / 2 < ν →
        ∀ (N i : ℕ),
          1 ≤ i →
            i < 2 * N →
              have b := max i (2 * N - i);
              ↑b * (↑b + 1) / (2 * ↑N * (2 * ↑N - 1)) * BesselAnswer.A ν N 1 ^ 2 ≤
                BesselAnswer.A ν N i ^ 2 - BesselAnswer.A ν N (i - 1) * BesselAnswer.A ν N (i + 1) := by
  sorry

theorem BesselAnswer.degree_zero :
    ∀ (ν : ℝ), -1 / 2 < ν → BesselAnswer.A ν 0 0 = 1 := by
  sorry

theorem BesselAnswer.endpoints :
    ∀ (ν : ℝ),
      -1 / 2 < ν → ∀ (N : ℕ), 1 ≤ N → BesselAnswer.A ν N 0 = 0 ∧ BesselAnswer.A ν N (2 * N) = 0 := by
  sorry

theorem BesselAnswer.interior_positive :
    ∀ (ν : ℝ), -1 / 2 < ν → ∀ (N i : ℕ), 1 ≤ i → i < 2 * N → 0 < BesselAnswer.A ν N i := by
  sorry

end