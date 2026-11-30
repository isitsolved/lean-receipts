module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt c0cb73d01bec; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Carpet.gridDominates

theorem Carpet.grid_domination_number :
    ∀ (n : ℕ),
      2 ≤ n → IsLeast {m | ∃ P, Carpet.gridDominates n P ∧ P.card = m} (2 ^ (3 * n - 2) + 2) := by
  sorry

end