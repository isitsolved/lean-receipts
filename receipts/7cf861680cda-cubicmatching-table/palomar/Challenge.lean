module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 7cf861680cda; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   CubicDescent.top
--   CubicDescent.bot
--   Conic.dt
--   Conic.dh

theorem CubicDescent.table :
    ∀ (i j : Fin 5),
      have a := ↑↑i;
      have b := ↑↑j;
      a ≠ 0 ∨ b ≠ 0 →
        CubicDescent.top a b % 5 ≠ 0 ∧
          (CubicDescent.bot a b % 5 = 0 ∨ CubicDescent.top a b % 5 = 4 * CubicDescent.bot a b % 5) := by
  sorry

theorem CubicDescent.exclude :
    ∀ (a b : Int),
      a % 5 ≠ 0 ∨ b % 5 ≠ 0 → CubicDescent.top a b ≠ 0 ∧ CubicDescent.top a b ≠ CubicDescent.bot a b := by
  sorry

theorem CubicDescent.genus :
    ∀ (c x : Nat), 2 * c = 2 + 252 * 3 → 2 * x = 2 + 84 → c = 379 ∧ x = 43 ∧ 3 * x + 3 * x + 2 * 2 < c := by
  sorry

theorem CubicDescent.intersection :
    ∀ (s pa : Int), 2 * s ≤ 6 * 6 → 2 * pa = 2 + s + 2 * 3 * 84 → pa ≤ 262 := by
  sorry

theorem Conic.transversal :
    ∀ (d c₀ c₁ cInf : Nat),
      3 ^ 17 ≤ d → 3 * c₀ = d → 2 * c₁ ≤ d + 3 ^ 9 → 126 * cInf ≤ d + 3 ^ 17 + 124 * 3 ^ 12 → c₀ + c₁ + cInf < d := by
  sorry

theorem Conic.genera :
    Conic.dt + 2 = 2 * 394 + 36 ∧
      3 * Conic.dt + 2 = 2 * 1180 + 108 ∧ Conic.dh + 2 = 2 * 791 + 36 ∧ 3 * Conic.dh + 2 = 2 * 2371 + 108 := by
  sorry

end