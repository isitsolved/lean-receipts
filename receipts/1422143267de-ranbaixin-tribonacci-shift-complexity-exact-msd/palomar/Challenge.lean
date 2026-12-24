module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 1422143267de; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   FibShift.Generates
--   FibShift.Word
--   FibShift.OK
--   FibShift.value
--   FibShift.act
--   FibShift.run
--   FibShift.fibPrefix

theorem FibShift.exact_msd :
    ∀ (s : ℕ),
      2 ≤ s →
        have k := s.greatestFib - 1;
        have d := Nat.fib (k + 2) - 1 - s;
        IsLeast {n | ∃ A, FibShift.Generates A s} (k + d.zeckendorf.getLast?.getD k) := by
  sorry

theorem FibShift.small_msd :
    IsLeast {n | ∃ A, FibShift.Generates A 0} 2 ∧ IsLeast {n | ∃ A, FibShift.Generates A 1} 3 := by
  sorry

theorem FibShift.fibonacci_regular :
    ∃ M v t,
      ∀ (w : FibShift.Word),
        FibShift.OK w → IsLeast {n | ∃ A, FibShift.Generates A (FibShift.value w)} (∑ j, t j * FibShift.act M v w j) := by
  sorry

theorem FibShift.exact_domain :
    ∀ (s : ℕ),
      ∃ n,
        IsLeast {k | ∃ A, FibShift.Generates A s} n ∧
          IsLeast {k | ∃ A, FibShift.Generates A s ∧ ∀ (w : FibShift.Word), ¬FibShift.OK w → FibShift.run A w = none} n := by
  sorry

theorem FibShift.morphic_word :
    ∀ (r : ℕ),
      List.length (FibShift.fibPrefix r) = Nat.fib (r + 2) ∧
        ∀ i < Nat.fib (r + 2), (FibShift.fibPrefix r)[i]? = some (decide (i.zeckendorf.getLast? = some 2)) := by
  sorry

end