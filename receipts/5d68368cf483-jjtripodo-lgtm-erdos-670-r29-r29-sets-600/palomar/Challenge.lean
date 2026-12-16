module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5d68368cf483; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos670.HasSeparatedDistances

theorem Erdos670.r29_sets_600 :
    ∀ (N : ℕ),
      ∃ n, N ≤ n ∧ 600 ≤ n ∧ ∃ A, A.card = n ∧ Erdos670.HasSeparatedDistances A ∧ Metric.diam ↑A < 499 / 500 * ↑n ^ 2 := by
  sorry

end