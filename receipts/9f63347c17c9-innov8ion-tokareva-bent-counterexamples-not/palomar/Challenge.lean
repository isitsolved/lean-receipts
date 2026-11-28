module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 9f63347c17c9; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Tokareva.TokarevaConjecture
--   Tokareva.HasDegreeLE
--   Tokareva.IsBentSum
--   Tokareva.TokarevaDerivativeConjecture

theorem Tokareva.not_tokarevaConjecture :
    ¬Tokareva.TokarevaConjecture := by
  sorry

theorem Tokareva.exists_not_isBentSum :
    ∀ (n : ℕ), Even n → 8 ≤ n → ∃ f, Tokareva.HasDegreeLE f (n / 2) ∧ ¬Tokareva.IsBentSum f := by
  sorry

theorem Tokareva.not_tokarevaDerivativeConjecture :
    ¬Tokareva.TokarevaDerivativeConjecture := by
  sorry

end