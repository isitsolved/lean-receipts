module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2cbcee4c7918; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos1220.FOL.Erdos1220

theorem Erdos1220.FOL.erdos1220_not_provable :
    ¬Erdos501.FOL.ZFC ⊨ᵇ Erdos1220.FOL.Erdos1220 := by
  sorry

theorem Erdos1220.FOL.erdos1220_sentence_faithful :
    ZFSet.{0} ⊨ Erdos1220.FOL.Erdos1220 ↔ Erdos1220.Problem1220 := by
  sorry

end