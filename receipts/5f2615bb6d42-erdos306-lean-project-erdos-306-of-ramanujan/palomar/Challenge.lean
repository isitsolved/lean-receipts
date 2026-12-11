module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5f2615bb6d42; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos306.RamanujanInequality

theorem Erdos306.erdos_306_of_ramanujan :
    Erdos306.RamanujanInequality →
      ∀ (q : ℚ),
        0 < q →
          Squarefree q.den → ∃ F, (∀ n ∈ F, ∃ p r, Nat.Prime p ∧ Nat.Prime r ∧ p ≠ r ∧ n = p * r) ∧ ∑ n ∈ F, 1 / ↑n = q := by
  sorry

end