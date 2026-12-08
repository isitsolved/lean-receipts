module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a50d7a635124; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   EFXExcessFour.ExcessFourStatement

theorem EFXExcessFour.excess_four :
    EFXExcessFour.ExcessFourStatement := by
  sorry

end