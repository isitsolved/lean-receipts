module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ddaa9111734b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Quaternary.conjecture41

theorem Quaternary.liang_conjecture41_counterexample :
    ¬Quaternary.conjecture41 := by
  sorry

end