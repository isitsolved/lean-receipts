module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ecfb74e0c3b1; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   TriangularRamsey.T9
--   TriangularRamsey.equilateral

theorem TriangularRamsey.no_proper_three_coloring :
    ∀ (color : TriangularRamsey.T9 → Fin 3),
      ∃ p q r, TriangularRamsey.equilateral ↑p ↑q ↑r ∧ color p = color q ∧ color p = color r := by
  sorry

end