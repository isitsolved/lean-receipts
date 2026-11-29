module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3a5ee8815764; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem BealCubeDescent3.cv_sq :
    ∀ (c f₁ : ℤ) (m : ℕ), c * (f₁ ^ (2 * m + 1) * c ^ m) ^ 2 = (c * f₁ ^ 2) ^ (2 * m + 1) := by
  sorry

theorem BealCubeDescent3.split_eq :
    ∀ (u v c D W δ : ℤ), 3 * u ^ 2 - c * v ^ 2 = δ * W → c * v ^ 2 = D → 3 * u ^ 2 = D + δ * W := by
  sorry

theorem BealCubeDescent3.half_split_eq :
    ∀ (u v c D W δ : ℤ),
      3 * u ^ 2 - c * v ^ 2 = 8 * δ * W → c * v ^ 2 = D → 3 * u ^ 2 = D + 8 * δ * W := by
  sorry

theorem BealCubeDescent3.odd_pow_sign :
    ∀ (w : ℤ) (m : ℕ), -w ^ (2 * m + 1) = (-w) ^ (2 * m + 1) := by
  sorry

theorem BealCubeDescent2.three_div_identity :
    ∀ (u P ε : ℤ),
      P = 27 * (u ^ 2 - ε) → u * (3 * u ^ 2 - P) = 3 * (u * (9 * ε - 8 * u ^ 2)) := by
  sorry

theorem BealCubeDescent.endgame_identity :
    ∀ (u P ε : ℤ), 3 * u ^ 2 - P = ε → u * (u ^ 2 - 3 * P) = u * (3 * ε - 8 * u ^ 2) := by
  sorry

theorem BealCubeDescent.not_sq_8_plus :
    ∀ (s t : ℤ), t ^ 2 ≠ 8 * s ^ 4 + 3 := by
  sorry

end