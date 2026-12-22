module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 4158cca2a11e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   IV.Model.Statement

theorem IV.Model.theorem_IV :
    ∀ (d : ℕ), 3 ≤ d → IV.Model.Statement d := by
  sorry

end