module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt cf89afd4c078; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos341.GreedyExtension
--   Erdos341.Seed
--   Erdos341.S
--   Erdos341.enumeration
--   Erdos341.LeastGreedyStep
--   Erdos341.EventuallyPeriodic
--   Erdos341.gap

theorem Erdos341FC.erdos_341 :
    ¬∀ (a : ℕ → ℕ),
        StrictMono a →
          0 < a 0 →
            (∀ᶠ (n : ℕ) in Filter.atTop, IsLeast {x | a n < x ∧ x ∉ {x | ∃ i ≤ n, ∃ j ≤ n, a i + a j = x}} (a (n + 1))) →
              have d := fun i => ↑(a (i + 1)) - ↑(a i);
              ∃ p > 0, ∀ᶠ (m : ℕ) in Filter.atTop, d (m + p) = d m := by
  sorry

theorem Erdos341.not_erdos_341 :
    ∃ a,
      StrictMono a ∧
        (∀ (n : ℕ), 0 < a n) ∧
          (∃ k,
              ∀ (n : ℕ),
                k ≤ n →
                  (¬∃ i ≤ n, ∃ j ≤ n, a i + a j = a (n + 1)) ∧
                    ∀ (t : ℕ), a n < t → t < a (n + 1) → ∃ i ≤ n, ∃ j ≤ n, a i + a j = t) ∧
            ¬∃ N p, 0 < p ∧ ∀ (n : ℕ), N ≤ n → a (n + p + 1) - a (n + p) = a (n + 1) - a n := by
  sorry

theorem Erdos341.erdos_341_negative :
    Erdos341.GreedyExtension Erdos341.Seed Erdos341.S 97 ∧
      (∃ i, Erdos341.enumeration i = 97 ∧ ∀ (j : ℕ), i ≤ j → Erdos341.LeastGreedyStep Erdos341.enumeration j) ∧
        ¬Erdos341.EventuallyPeriodic Erdos341.gap := by
  sorry

end