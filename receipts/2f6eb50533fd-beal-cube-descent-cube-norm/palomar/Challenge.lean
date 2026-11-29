module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2f6eb50533fd; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem BealCubeDescent.cube_norm :
    ∀ (u v b : ℤ),
      (u * (u ^ 2 - 3 * b * v ^ 2)) ^ 2 + b * (v * (3 * u ^ 2 - b * v ^ 2)) ^ 2 = (u ^ 2 + b * v ^ 2) ^ 3 := by
  sorry

theorem BealCubeDescent.endgame_identity :
    ∀ (u P ε : ℤ), 3 * u ^ 2 - P = ε → u * (u ^ 2 - 3 * P) = u * (3 * ε - 8 * u ^ 2) := by
  sorry

theorem BealCubeDescent.half_identity :
    ∀ (u P δ : ℤ), 3 * u ^ 2 - P = 8 * δ → u * (u ^ 2 - 3 * P) = 8 * (u * (3 * δ - u ^ 2)) := by
  sorry

theorem BealCubeDescent.not_sq_8_plus :
    ∀ (s t : ℤ), t ^ 2 ≠ 8 * s ^ 4 + 3 := by
  sorry

theorem BealCubeDescent.not_sq_8_minus :
    ∀ (s t : ℤ), t ^ 2 ≠ 8 * s ^ 4 - 3 := by
  sorry

theorem BealCubeDescent.not_sq_24_minus :
    ∀ (s t : ℤ), t ^ 2 ≠ 24 * s ^ 4 - 1 := by
  sorry

theorem BealCubeDescent.not_diff_3 :
    ∀ (s t : ℤ), s ^ 4 - t ^ 2 ≠ 3 := by
  sorry

theorem BealCubeDescent.three_case_identity :
    ∀ (s t P : ℤ),
      t ^ 2 = 24 * s ^ 4 + 1 → P = 27 * s ^ 4 + 1 → (3 * t - 1) * (3 * t + 1) = 8 * P := by
  sorry

theorem BealCubeDescent.three_case_identity_half :
    ∀ (s t P : ℤ),
      t ^ 2 = 3 * s ^ 4 + 1 → P = 27 * s ^ 4 + 8 → (3 * t - 1) * (3 * t + 1) = P := by
  sorry

end