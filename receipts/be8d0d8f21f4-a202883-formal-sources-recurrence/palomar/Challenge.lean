module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt be8d0d8f21f4; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   A202883.a
--   A202883.shifted
--   A202883.numeratorCoeff

theorem A202883.recurrence :
    ∀ (n : Nat),
      A202883.a (n + 5) =
        6 * A202883.a (n + 4) + 2 * A202883.a (n + 3) + 46 * A202883.a (n + 2) + 25 * A202883.a (n + 1) + 36 * A202883.a n := by
  sorry

theorem A202883.initial :
    (A202883.a 0, A202883.a 1, A202883.a 2, A202883.a 3, A202883.a 4) = (1, 3, 35, 265, 1849) := by
  sorry

theorem A202883.generating_function_coefficients :
    ∀ (n : Nat),
      A202883.a (n + 1) =
        6 * A202883.shifted 1 n + 2 * A202883.shifted 2 n + 46 * A202883.shifted 3 n + 25 * A202883.shifted 4 n +
            36 * A202883.shifted 5 n +
          A202883.numeratorCoeff n := by
  sorry

end