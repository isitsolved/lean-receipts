module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 624af036d94f; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Letac.Stride.bit
--   Letac.Stride.Rows

theorem Letac.Stride.eliminate :
    ∀ (k t r s z : ℤ),
      r + s = 2 * t → (2 * k - 1) * z = 2 * r + (2 * k - 3) * t → 2 * s + (2 * k - 1) * z = (2 * k + 1) * t := by
  sorry

theorem Letac.Stride.noPrediction :
    ∀ (k s z q : ℤ),
      Letac.Stride.bit k →
        Letac.Stride.bit s →
          Letac.Stride.bit z → Letac.Stride.bit q → 2 * s + (2 * k - 1) * z = (2 * k + 1) * q → s = q ∧ z = q := by
  sorry

theorem Letac.Stride.copied :
    ∀ (s z q : ℤ), -1 ≤ s ∧ s ≤ 1 → -1 ≤ z ∧ z ≤ 1 → 2 * s + z = 3 * q → s = q ∧ z = q := by
  sorry

theorem Letac.Stride.otherCubic :
    ∀ (T r w : ℤ),
      T = 1 ∨ T = 2 → Letac.Stride.bit r → Letac.Stride.bit w → 1 - r + (3 - r - T) - w = 0 → r = 1 := by
  sorry

theorem Letac.Stride.otherSquare :
    ∀ (r d H : ℤ), H - r + d - (d + 1) - d = 0 → H = r + d + 1 := by
  sorry

theorem Letac.Stride.otherImpossible :
    ∀ (T r w d H PS RQ FW : ℤ),
      T = 1 ∨ T = 2 →
        Letac.Stride.bit r →
          Letac.Stride.bit w →
            1 - r + (3 - r - T) - w = 0 →
              H - r + d - (d + 1) - d = 0 →
                PS = d + 1 → RQ = H + r → d ≤ FW → PS - RQ + 2 * (3 - r - T) + (T - 2 + d) - FW = 0 → False := by
  sorry

theorem Letac.Stride.firstSquare :
    ∀ (x r l : ℤ),
      Letac.Stride.bit x → Letac.Stride.bit r → 0 ≤ l → x + l - r - l - 1 - l = 0 → x = 1 ∧ r = 0 ∧ l = 0 := by
  sorry

theorem Letac.Stride.firstSingles :
    ∀ (i j p q : ℤ),
      0 ≤ p → 0 ≤ j → i = 0 ∨ j = 0 → q = j → p - i - q + j + 1 = 0 → i = p + 1 ∧ j = 0 ∧ q = 0 := by
  sorry

theorem Letac.Stride.firstCubic :
    ∀ (T w z : ℤ),
      T = 1 ∨ T = 2 → 0 ≤ w → -1 + T + w = 0 → -2 + 2 * T + (T - 2) + z = 0 → T = 1 ∧ w = 0 ∧ z = 1 := by
  sorry

theorem Letac.Stride.integerRows :
    ∀ (c : Letac.Stride.Rows), 1 ≤ c.N ∧ c.L ≤ 1 ∧ (c.D = 1 ∨ c.D = -1 ∧ 2 ≤ c.i ∧ c.L ≤ -1) := by
  sorry

theorem Letac.Stride.smallRoot :
    ∀ (a i : ℝ), 0 < a → a < 1 → 2 ≤ i → 0 < 1 - (i + 1) * a + a ^ 3 → a < 1 - a := by
  sorry

theorem Letac.Stride.polynomialSign :
    ∀ (a N D L i : ℝ),
      0 < a →
        a < 1 →
          1 ≤ N →
            L ≤ 1 →
              D = 1 ∨ D = -1 ∧ 2 ≤ i ∧ L ≤ -1 →
                0 < 1 - (i + 1) * a + a ^ 3 → 0 < a ^ 4 - a ^ 3 + L * a ^ 2 - (L + N - D) * a + N := by
  sorry

theorem Letac.Stride.firstImpossible :
    ∀ (c : Letac.Stride.Rows) (a : ℝ),
      0 < a →
        a < 1 → 0 < 1 - (↑c.i + 1) * a + a ^ 3 → a ^ 4 - a ^ 3 + ↑c.L * a ^ 2 - (↑c.L + ↑c.N - ↑c.D) * a + ↑c.N = 0 → False := by
  sorry

end