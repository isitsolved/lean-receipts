module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 8313fb965ae3; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   YoungRuns1a.EventuallyPRecursive
--   YoungRuns1a.G

theorem YoungRuns1a.kauers_zeilberger_conjecture_1a :
    ¬YoungRuns1a.EventuallyPRecursive fun n => ↑(YoungRuns1a.G n) := by
  sorry

end