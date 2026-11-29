module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt e3f670ba16af; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   LW317.hR
--   LW317.LW

theorem LW317.lewis_won_3_17 :
    ∀ (n : ℕ),
      4 ≤ n →
        ∀ (x : ℝ),
          0 < x →
            LW317.hR x = ↑n →
              ∀ (m : ℕ), 2 * m ≤ n → (∀ (m' : ℕ), 2 * m' ≤ n → LW317.LW n m' ≤ LW317.LW n m) → x < ↑m ∧ ↑m < x + 2 := by
  sorry

theorem LW317.m_star_exists_unique :
    ∀ (n : ℕ), 3 ≤ n → ∃! x, 0 < x ∧ LW317.hR x = ↑n := by
  sorry

theorem LW317.lewis_won_3_17_fails_at_three :
    LW317.hR 1 = 3 ∧
      (∀ (m' : ℕ), 2 * m' ≤ 3 → LW317.LW 3 m' ≤ LW317.LW 3 1) ∧
        (∀ (m' : ℕ), 2 * m' ≤ 3 → LW317.LW 3 m' = LW317.LW 3 1 → m' = 1) ∧ ¬1 < ↑1 := by
  sorry

end