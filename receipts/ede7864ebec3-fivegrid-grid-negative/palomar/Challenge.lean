module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ede7864ebec3; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   FiveGrid.tensor
--   FiveGrid.entry
--   FiveGrid.quadratic
--   FiveGrid.four
--   FiveGrid.six

theorem FiveGrid.grid_negative :
    ∑ x, ∑ y, FiveGrid.tensor 5 x * FiveGrid.tensor 5 y * FiveGrid.entry 5 0 0 x y < -(1 / 51000) := by
  sorry

theorem FiveGrid.grid_form :
    ∀ (n : ℕ) (s e : ℤ),
      ∑ x, ∑ y, FiveGrid.tensor n x * FiveGrid.tensor n y * FiveGrid.entry n s e x y = FiveGrid.quadratic n s e := by
  sorry

theorem FiveGrid.compress :
    ∀ (f : ℤ → ℚ), (FiveGrid.four fun x => FiveGrid.four fun y => f (x * y)) = FiveGrid.six f := by
  sorry

end