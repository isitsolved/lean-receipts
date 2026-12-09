module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt b6f393c2b573; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   HyperlinearNotSofic.IsHyperlinearGroup
--   HyperlinearNotSofic.IsSoficGroup

theorem HyperlinearNotSofic.exists_countable_hyperlinear_not_sofic :
    ∃ G x,
      Countable G ∧ HyperlinearNotSofic.IsHyperlinearGroup G ∧ ¬HyperlinearNotSofic.IsSoficGroup G := by
  sorry

end