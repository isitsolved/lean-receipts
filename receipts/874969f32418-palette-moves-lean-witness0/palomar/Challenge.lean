module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 874969f32418; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   PaletteMoves.w0.length
--   PaletteMoves.w0.eraseDups.length
--   PaletteMoves.colours
--   PaletteMoves.w0
--   PaletteMoves.w1.length
--   PaletteMoves.w1.eraseDups.length
--   PaletteMoves.w1
--   PaletteMoves.w2.length
--   PaletteMoves.w2.eraseDups.length
--   PaletteMoves.w2
--   PaletteMoves.w3.length
--   PaletteMoves.w3.eraseDups.length
--   PaletteMoves.w3

theorem PaletteMoves.witness0 :
    PaletteMoves.w0.length = 77 ∧
      PaletteMoves.w0.eraseDups.length = 7 ∧
        ∀ (a d : Nat), 0 < d → a + 3 * d < 77 → 3 ≤ PaletteMoves.colours PaletteMoves.w0 a d := by
  sorry

theorem PaletteMoves.witness1 :
    PaletteMoves.w1.length = 77 ∧
      PaletteMoves.w1.eraseDups.length = 7 ∧
        ∀ (a d : Nat), 0 < d → a + 3 * d < 77 → 3 ≤ PaletteMoves.colours PaletteMoves.w1 a d := by
  sorry

theorem PaletteMoves.witness2 :
    PaletteMoves.w2.length = 77 ∧
      PaletteMoves.w2.eraseDups.length = 7 ∧
        ∀ (a d : Nat), 0 < d → a + 3 * d < 77 → 3 ≤ PaletteMoves.colours PaletteMoves.w2 a d := by
  sorry

theorem PaletteMoves.witness3 :
    PaletteMoves.w3.length = 77 ∧
      PaletteMoves.w3.eraseDups.length = 7 ∧
        ∀ (a d : Nat), 0 < d → a + 3 * d < 77 → 3 ≤ PaletteMoves.colours PaletteMoves.w3 a d := by
  sorry

end