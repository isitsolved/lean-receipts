module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 43f1a70a1e4d; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   WindowSeventy.word70.length
--   WindowSeventy.word70.eraseDups.length
--   WindowSeventy.block
--   WindowSeventy.word70
--   WindowSeventy.colours
--   WindowSeventy.quarter20.length
--   WindowSeventy.quarter20.eraseDups.length
--   WindowSeventy.quarter20
--   WindowSeventy.quarter19.length
--   WindowSeventy.quarter19.eraseDups.length
--   WindowSeventy.quarter19

theorem WindowSeventy.witness70 :
    WindowSeventy.word70.length = 70 ∧
      WindowSeventy.word70.eraseDups.length = 7 ∧
        (WindowSeventy.block WindowSeventy.word70 3 1 18).eraseDups.length = 4 ∧
          ∀ (a d : Nat), 0 < d → a + 3 * d < 70 → 3 ≤ WindowSeventy.colours WindowSeventy.word70 a d := by
  sorry

theorem WindowSeventy.witnessQuarter20 :
    WindowSeventy.quarter20.length = 78 ∧
      WindowSeventy.quarter20.eraseDups.length = 8 ∧
        (WindowSeventy.block WindowSeventy.quarter20 0 4 19).eraseDups.length = 4 ∧
          (WindowSeventy.block WindowSeventy.quarter20 4 4 19).eraseDups.length = 4 ∧
            ∀ (a d : Nat), 0 < d → a + 3 * d < 78 → 3 ≤ WindowSeventy.colours WindowSeventy.quarter20 a d := by
  sorry

theorem WindowSeventy.witnessQuarter19 :
    WindowSeventy.quarter19.length = 78 ∧
      WindowSeventy.quarter19.eraseDups.length = 8 ∧
        (WindowSeventy.block WindowSeventy.quarter19 2 4 19).eraseDups.length = 4 ∧
          ∀ (a d : Nat), 0 < d → a + 3 * d < 78 → 3 ≤ WindowSeventy.colours WindowSeventy.quarter19 a d := by
  sorry

end