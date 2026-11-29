module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 327c3b1b7832; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem BealSecondDescent.disc_F :
    ∀ (e f C : ℤ),
      (3 * e) ^ 2 * (3 * f * C) ^ 2 - 4 * f * (3 * f * C) ^ 3 - 4 * (3 * e) ^ 3 * (e * C) - 27 * f ^ 2 * (e * C) ^ 2 +
          18 * f * (3 * e) * (3 * f * C) * (e * C) =
        -108 * C * (e ^ 2 - C * f ^ 2) ^ 2 := by
  sorry

theorem BealSecondDescent.norm_alpha :
    ∀ (x y D : ℤ), y ^ 2 = x ^ 3 + D → y ^ 2 - D = x ^ 3 := by
  sorry

theorem BealSecondDescent.root_rule :
    ∀ (C : ZMod 9),
      C = 2 ∨ C = 5 ∨ C = 8 → (C ^ 5 = 5 ∨ C ^ 5 = 7 ↔ C = 2) ∧ (C = 5 ∨ C = 7 ↔ C = 5) := by
  sorry

end