module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3ca5f26843cd; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Katsumoto.leastMissing

theorem Katsumoto.A354414 :
    ∀ {n k : ℕ},
      2 ≤ k →
        Nat.fib k ≤ n →
          n < Nat.fib (k + 1) → Katsumoto.leastMissing n = (n + 1) * Nat.fib (k + 2) - Nat.fib k * Nat.fib (k + 1) := by
  sorry

theorem Katsumoto.difference_iff :
    ∀ {k n : ℕ},
      2 ≤ k →
        0 < n →
          (↑(Katsumoto.leastMissing n) - ↑(Katsumoto.leastMissing (n - 1)) = ↑(Nat.fib (k + 2)) ↔
            Nat.fib k ≤ n ∧ n < Nat.fib (k + 1)) := by
  sorry

end