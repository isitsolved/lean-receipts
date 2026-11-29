module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 6dfdfd619d1b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem BealCubeDescent2.three_div_identity :
    ∀ (u P ε : ℤ),
      P = 27 * (u ^ 2 - ε) → u * (3 * u ^ 2 - P) = 3 * (u * (9 * ε - 8 * u ^ 2)) := by
  sorry

theorem BealCubeDescent2.three_div_identity_half :
    ∀ (u P : ℤ),
      P = 27 * (u ^ 2 + 8) → u * (3 * u ^ 2 - P) = -24 * (u * (u ^ 2 + 9)) := by
  sorry

theorem BealCubeDescent2.not_sq_8_minus_9 :
    ∀ (s t : ℤ), t ^ 2 ≠ 8 * s ^ 4 - 9 := by
  sorry

theorem BealCubeDescent2.not_sq_72_minus_1 :
    ∀ (s t : ℤ), t ^ 2 ≠ 72 * s ^ 4 - 1 := by
  sorry

theorem BealCubeDescent2.odd_not_sq_plus_9 :
    ∀ (s t : ℤ), s % 2 = 1 → t ^ 2 ≠ s ^ 4 + 9 := by
  sorry

theorem BealCubeDescent2.mod3_case_b :
    ∀ (u v c : ZMod 3), v ≠ 0 → c = 2 → u ^ 2 - c * v ^ 2 ≠ 0 := by
  sorry

theorem BealCubeDescent.endgame_identity :
    ∀ (u P ε : ℤ), 3 * u ^ 2 - P = ε → u * (u ^ 2 - 3 * P) = u * (3 * ε - 8 * u ^ 2) := by
  sorry

theorem BealCubeDescent.three_case_identity :
    ∀ (s t P : ℤ),
      t ^ 2 = 24 * s ^ 4 + 1 → P = 27 * s ^ 4 + 1 → (3 * t - 1) * (3 * t + 1) = 8 * P := by
  sorry

end