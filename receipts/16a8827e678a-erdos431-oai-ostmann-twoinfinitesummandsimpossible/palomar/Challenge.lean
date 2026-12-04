module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 16a8827e678a; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OAI.Ostmann.TwoInfiniteSummandsImpossible
--   OAI.Ostmann.InverseGoldbach

theorem OAI.Ostmann.twoInfiniteSummandsImpossible :
    OAI.Ostmann.TwoInfiniteSummandsImpossible := by
  sorry

theorem OAI.Ostmann.inverseGoldbach :
    OAI.Ostmann.InverseGoldbach := by
  sorry

end