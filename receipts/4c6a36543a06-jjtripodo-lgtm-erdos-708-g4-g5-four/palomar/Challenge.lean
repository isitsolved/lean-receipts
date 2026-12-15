module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 4c6a36543a06; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Erdos708.erdos_708.variants.four :
    IsLeast {k | Erdos708.ExactCover 4 k} 5 := by
  sorry

theorem Erdos708.erdos_708.variants.five :
    IsLeast {k | Erdos708.ExactCover 5 k} 6 := by
  sorry

end