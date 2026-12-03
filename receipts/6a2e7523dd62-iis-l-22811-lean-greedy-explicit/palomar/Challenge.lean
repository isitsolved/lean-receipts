module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 6a2e7523dd62; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   QuarticGreedy.sequence
--   QuarticGreedy.values
--   QuarticGreedy.slot

theorem QuarticGreedy.greedy_explicit :
    ∀ (n : ℕ),
      0 < n →
        QuarticGreedy.sequence n =
          if n ≤ 13 then n else 2 ^ ((n - 14) / 12) * QuarticGreedy.values (QuarticGreedy.slot (n - 14)) := by
  sorry

theorem QuarticGreedy.greedy_doubling :
    ∀ (n : ℕ), 25 < n → QuarticGreedy.sequence n = 2 * QuarticGreedy.sequence (n - 12) := by
  sorry

end