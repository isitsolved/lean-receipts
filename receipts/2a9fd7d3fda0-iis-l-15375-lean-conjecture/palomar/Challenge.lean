module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2a9fd7d3fda0; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SqrtTwoRecords.IsRecord
--   SqrtTwoRecords.alpha
--   SqrtTwoRecords.approximation

theorem SqrtTwoRecords.conjecture :
    ∀ (i : ℕ),
      ∃ n,
        SqrtTwoRecords.IsRecord n (round (SqrtTwoRecords.alpha + √↑n)) ∧
          SqrtTwoRecords.approximation n = (GenContFract.of √2).convs (i + 1) := by
  sorry

theorem SqrtTwoRecords.initial_absent :
    ∀ {n : ℕ} {b : ℤ}, SqrtTwoRecords.IsRecord n b → SqrtTwoRecords.approximation n ≠ 1 := by
  sorry

end