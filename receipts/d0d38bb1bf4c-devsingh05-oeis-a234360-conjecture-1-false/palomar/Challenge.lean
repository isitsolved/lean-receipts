module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d0d38bb1bf4c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OeisA234360.a

theorem OeisA234360.conjecture_1_false :
    ¬∀ (n : ℕ), 1 < n → 0 < OeisA234360.a n := by
  sorry

theorem OeisA234360.conjecture_3_false :
    ¬∀ (n : ℕ), 1 < n → ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1) := by
  sorry

theorem OeisA234360.conjecture_4_false :
    ¬∀ (n : ℕ),
        3 < n → ∃ k, 0 < k ∧ k < n ∧ ∃ p, Nat.Prime p ∧ (p + 1) ^ 2 = k ^ 2 * (k + 1) ^ (n - k).totient := by
  sorry

end