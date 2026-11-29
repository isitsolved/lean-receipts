module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 81c5125b2a4f; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Jaffe.g
--   Jaffe.Expressible
--   Jaffe.f

theorem Jaffe.conjecture_7_2 :
    ∀ (a b : ℕ), 2 ≤ a → 2 ≤ b → a.Coprime b → ↑(4 * (a * b - a - b)) ≤ Jaffe.g a b := by
  sorry

theorem Jaffe.conjecture_7_2_witness :
    ∀ (a b : ℕ),
      2 ≤ a → 2 ≤ b → a.Coprime b → ∃ N, ¬Jaffe.Expressible a b N ∧ 4 * Jaffe.f a b ≤ ↑N := by
  sorry

end