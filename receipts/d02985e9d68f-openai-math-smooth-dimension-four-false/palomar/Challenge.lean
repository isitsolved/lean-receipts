module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d02985e9d68f; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OAI.Geometry.SmoothPoincare.SmoothConjectureFor

theorem OAI.Geometry.SmoothPoincare.smooth_dimension_four_false :
    ¬OAI.Geometry.SmoothPoincare.SmoothConjectureFor 4 := by
  sorry

end