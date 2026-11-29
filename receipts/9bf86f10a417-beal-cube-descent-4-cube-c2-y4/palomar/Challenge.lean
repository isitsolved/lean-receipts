module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 9bf86f10a417; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem BealUnitLocal.cube_C2_Y4 :
    ∀ (B : ZMod 9),
      B ^ 4 - 2 * 4 ^ 2 = 1 ∨ B ^ 4 - 2 * 4 ^ 2 = -1 →
        ∃ x y, x ^ 3 + 3 * 2 * x * y ^ 2 = B ^ 2 ∧ 3 * x ^ 2 * y + 2 * y ^ 3 = 4 := by
  sorry

theorem BealUnitLocal.cube_C2_Y5 :
    ∀ (B : ZMod 9),
      B ^ 4 - 2 * 5 ^ 2 = 1 ∨ B ^ 4 - 2 * 5 ^ 2 = -1 →
        ∃ x y, x ^ 3 + 3 * 2 * x * y ^ 2 = B ^ 2 ∧ 3 * x ^ 2 * y + 2 * y ^ 3 = 5 := by
  sorry

theorem BealUnitLocal.cube_C5_Y1 :
    ∀ (B : ZMod 9),
      B ^ 4 - 5 * 1 ^ 2 = 1 ∨ B ^ 4 - 5 * 1 ^ 2 = -1 →
        ∃ x y, x ^ 3 + 3 * 5 * x * y ^ 2 = B ^ 2 ∧ 3 * x ^ 2 * y + 5 * y ^ 3 = 1 := by
  sorry

theorem BealUnitLocal.cube_C5_Y8 :
    ∀ (B : ZMod 9),
      B ^ 4 - 5 * 8 ^ 2 = 1 ∨ B ^ 4 - 5 * 8 ^ 2 = -1 →
        ∃ x y, x ^ 3 + 3 * 5 * x * y ^ 2 = B ^ 2 ∧ 3 * x ^ 2 * y + 5 * y ^ 3 = 8 := by
  sorry

theorem BealUnitLocal.f4_cubes_trivial :
    ∀ (a b : ZMod 2),
      (a, b) ≠ (0, 0) →
        have s0 := a ^ 2 + b ^ 2;
        have s1 := b ^ 2 + 2 * a * b;
        (a * s0 + b * s1, a * s1 + b * s0 + b * s1) = (1, 0) := by
  sorry

end