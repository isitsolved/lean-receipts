module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt e605577c13c9; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   FibWitness.IntegralMean
--   FibWitness.f

theorem FibWitness.conjecture_false :
    ¬∀ (t : ℕ), 5 ≤ t → Odd t → ¬FibWitness.IntegralMean (Nat.fib t) := by
  sorry

theorem FibWitness.example1 :
    FibWitness.IntegralMean (Nat.fib 11722668338515531) := by
  sorry

theorem FibWitness.example2 :
    FibWitness.IntegralMean (Nat.fib 15655599837762881) := by
  sorry

theorem FibWitness.example3 :
    FibWitness.IntegralMean (Nat.fib 43751231619735900774341) := by
  sorry

theorem FibWitness.integral_of_dvd :
    ∀ (t : ℕ),
      4 * t ∣ Nat.fib t + 3 → Nat.fib t ∣ ∑ i ∈ Finset.range (Nat.fib t + 1), Nat.fib i := by
  sorry

theorem FibWitness.residue_table :
    (FibWitness.f 46890673354062124 11722668338515531).val = 46890673354062121 ∧
      (FibWitness.f 62622399351051524 15655599837762881).val = 62622399351051521 ∧
        (FibWitness.f 175004926478943603097364 43751231619735900774341).val = 175004926478943603097361 := by
  sorry

theorem FibWitness.first_neighbors :
    (FibWitness.f 46890673354062124 (11722668338515531 + 1)).val = 10246444951041737 ∧
      (FibWitness.f 46890673354062124 (11722668338515531 - 1)).val = 10246444951041740 := by
  sorry

end