module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a120fef1655b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos708.PrizeStatement.SizeSuffices

theorem Erdos708.PrizeStatement.main :
    ∀ ε > 0,
      ∀ᶠ (n : ℕ) in Filter.atTop, ∃ k, ↑k ≤ (2 + ε) * ↑n ∧ Erdos708.PrizeStatement.SizeSuffices n k := by
  sorry

end