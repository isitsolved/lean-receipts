module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3f39461901fd; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Menage.T

theorem Menage.strict_gcd_order :
    ∀ {n j k : ℕ},
      0 < j → j < n → 0 < k → k < n → n.gcd j < n.gcd k → n ≠ 6 ∨ k ≠ 3 → Menage.T n j < Menage.T n k := by
  sorry

theorem Menage.first_minimum :
    ∀ {n k : ℕ}, 0 < k → k < n → Menage.T n 1 ≤ Menage.T n k := by
  sorry

theorem Menage.exceptional_values :
    Menage.T 6 1 = 80 ∧ Menage.T 6 2 = 82 ∧ Menage.T 6 3 = 80 := by
  sorry

end