module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3f0e2f1fe3d9; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos130.GeneralPosition
--   Erdos130.HasKColoring

theorem Erdos130.erdos130_infinite_chromatic :
    ∃ A,
      A.Infinite ∧ Erdos130.GeneralPosition A ∧ ∀ (k : ℕ), ¬Erdos130.HasKColoring A k := by
  sorry

end