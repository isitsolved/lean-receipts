module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5aa6100a2013; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   FlatDurer.DurerConjecture
--   FlatDurer.WeakFlatDurer
--   FlatDurer.StrongFlatDurer

theorem FlatDurer.not_durerConjecture :
    ¬FlatDurer.DurerConjecture := by
  sorry

theorem FlatDurer.not_weakFlatDurer :
    ¬FlatDurer.WeakFlatDurer := by
  sorry

theorem FlatDurer.not_strongFlatDurer :
    ¬FlatDurer.StrongFlatDurer := by
  sorry

end