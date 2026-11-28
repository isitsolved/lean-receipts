module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt fac2b8b5b1b1; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   FibSpacing.IntegralMean

theorem FibSpacing.local_period :
    ∀ (a d p : ℕ),
      Nat.Prime p →
        p ≠ 5 → ¬p ∣ d → (∀ j < 3 * p, FibSpacing.IntegralMean (a + j * d)) → p ∣ Nat.fib d ∧ ↑(Nat.fib (d + 1)) = 1 := by
  sorry

theorem FibSpacing.fixed_difference_bound :
    ∀ (d : ℕ), 0 < d → ∃ k, ∀ (a : ℕ), ¬∀ j < k, FibSpacing.IntegralMean (a + j * d) := by
  sorry

end