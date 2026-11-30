module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 9c30bd523813; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   HuberTriangle.SourceConjecture
--   HuberTriangle.sourceRow

theorem HuberTriangle.source_conjecture_false :
    ¬HuberTriangle.SourceConjecture HuberTriangle.sourceRow := by
  sorry

end