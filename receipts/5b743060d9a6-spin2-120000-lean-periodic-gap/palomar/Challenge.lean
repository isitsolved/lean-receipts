module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5b743060d9a6; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SpinTwoRing.F
--   SpinTwoRing.x
--   SpinTwoRing.E

theorem SpinTwoRing.periodic_gap :
    ∀ {J : ℝ},
      0 < J →
        SpinTwoRing.F 296 (23 / 4) ≤ 4800 →
          -1 / 4440 ≤ SpinTwoRing.x 296 →
            SpinTwoRing.x 4736 ≤ 0 →
              J / 120000 < sInf ((fun n => SpinTwoRing.E J n 1 - SpinTwoRing.E J n 0) '' {n | 4 ≤ n ∧ Even n}) := by
  sorry

theorem SpinTwoRing.uniform_even :
    ∀ {J : ℝ},
      0 < J →
        SpinTwoRing.F 296 (23 / 4) ≤ 4800 →
          -1 / 4440 ≤ SpinTwoRing.x 296 →
            SpinTwoRing.x 4736 ≤ 0 →
              ∃ c, J / 120000 < c ∧ ∀ (n : ℕ), 4 ≤ n → Even n → c ≤ SpinTwoRing.E J n 1 - SpinTwoRing.E J n 0 := by
  sorry

theorem SpinTwoRing.even_liminf :
    ∀ {J : ℝ},
      0 < J →
        SpinTwoRing.F 296 (23 / 4) ≤ 4800 →
          -1 / 4440 ≤ SpinTwoRing.x 296 →
            SpinTwoRing.x 4736 ≤ 0 →
              have Δ := Filter.liminf (fun k => SpinTwoRing.E J (2 * k + 4) 1 - SpinTwoRing.E J (2 * k + 4) 0) Filter.atTop;
              J / 120000 < Δ ∧ Δ ≤ 2 * J := by
  sorry

theorem SpinTwoRing.size_bounds :
    ∀ {J : ℝ},
      0 < J →
        ∀ {n : ℕ},
          4 ≤ n ∧ Even n → 0 ≤ SpinTwoRing.E J n 1 - SpinTwoRing.E J n 0 ∧ SpinTwoRing.E J n 1 - SpinTwoRing.E J n 0 ≤ 2 * J := by
  sorry

end