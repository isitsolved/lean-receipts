module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt e0db590dff2d; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem OMA.solution :
    (fun n => ↑(Erdos101.numLinesWithFourPointMax n)) =o[Filter.atTop] fun n => ↑n ^ 2 := by
  sorry

end