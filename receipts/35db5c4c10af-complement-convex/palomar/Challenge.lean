module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 35db5c4c10af; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Letac.Complement.bit
--   Letac.First.digit
--   Letac.First.listed
--   Letac.First.cross

theorem Letac.Complement.convex :
    ∀ (a : ℝ) (u v : ℤ),
      Letac.Complement.bit u →
        Letac.Complement.bit v →
          (1 - a) * ↑u + a * ↑v = 0 ∨ (1 - a) * ↑u + a * ↑v = a ∨ (1 - a) * ↑u + a * ↑v = 1 - a ∨ (1 - a) * ↑u + a * ↑v = 1 := by
  sorry

theorem Letac.Complement.traceReduction :
    ∀ (T L N i j : ℤ),
      Letac.Complement.bit (1 - T) →
        1 ≤ N →
          N ≤ L - T →
            0 ≤ i →
              0 ≤ j →
                2 ≤ 3 - 2 * L - i * T - j * (3 - T) + L ∧ 3 - 2 * L - i * T - j * (3 - T) + L ≤ 3 →
                  T = 0 ∧ L = 1 ∧ N = 1 ∧ j = 0 := by
  sorry

theorem Letac.Complement.interval :
    ∀ (a : ℝ), 0 < a → a ^ 3 + a = 1 → 2 < 3 * a ∧ 10 * a < 7 := by
  sorry

theorem Letac.Complement.offset :
    ∀ (h delta : ℤ),
      Letac.Complement.bit h →
        Letac.Complement.bit (h + delta) →
          delta = 0 ∧ Letac.Complement.bit (h + 2 * delta) ∨
            delta = 1 ∧ h = 0 ∧ h + 2 * delta = 2 ∨ delta = -1 ∧ h = 1 ∧ h + 2 * delta = -1 := by
  sorry

theorem Letac.Complement.noEarlyChange :
    ∀ (h delta : ℤ),
      Letac.Complement.bit h → Letac.Complement.bit (h + 2 * delta) → delta = 0 := by
  sorry

theorem Letac.Complement.earlyProjection :
    ∀ (i E r : ℤ),
      Letac.Complement.bit i → r * (1 - E) = 0 → Letac.Complement.bit (1 - i - r * (1 - E)) := by
  sorry

theorem Letac.Complement.residual1 :
    ∀ (a : ℝ), a ^ 3 + a = 1 → 1 - a * (1 - a) - a * (1 - a) ^ 2 = 3 * a ^ 2 - a := by
  sorry

theorem Letac.Complement.narrowResidual :
    ∀ (a : ℝ), 0 < a → a ^ 3 + a = 1 → 3 * a ^ 2 - a < 3 * (1 - a) := by
  sorry

theorem Letac.Complement.combine :
    ∀ (a j s : ℝ),
      a ^ 3 + a = 1 →
        (j - s) * a * (1 - a) + s * (1 - a) ^ 2 + a * (1 - a) ^ 2 + a * (3 * a ^ 2 - a - j * (1 - a)) =
          4 - 3 * a - 3 * a ^ 2 + s * (1 - 3 * a + 2 * a ^ 2) := by
  sorry

theorem Letac.Complement.obstruction :
    ∀ (j s j' r' y' : ℤ),
      j ≤ 2 → 0 ≤ s → 0 ≤ j' → 0 ≤ r' → 0 ≤ y' → j' + r' - j * y' = -3 - s → r' + 3 * y' = 3 - 2 * s → False := by
  sorry

theorem Letac.First.cancel :
    ∀ (a u c d : ℝ) (m n m' n' r s t w k l : ℤ),
      a ^ 2 = ↑m + ↑n * a + ↑k * u + ↑r * c + ↑s * d →
        2 * a ^ 2 = ↑m' + ↑n' * a + ↑l * u + ↑t * c + ↑w * d →
          ↑(2 * k - l) * u = ↑(m' - 2 * m) + ↑(n' - 2 * n) * a + ↑(t - 2 * r) * c + ↑(w - 2 * s) * d := by
  sorry

theorem Letac.First.nonzero :
    ∀ (k l r s t w : ℤ),
      l = 0 ∨ l = 1 →
        Letac.First.digit r s →
          Letac.First.digit t w →
            (k = 0 → r = 0 → s = 0 → False) → (2 * k - l = 0 → t - 2 * r = 0 ∧ w - 2 * s = 0) → 2 * k - l ≠ 0 := by
  sorry

theorem Letac.First.twice :
    ∀ (x y : ℚ) (m r s t w : ℤ),
      Letac.First.digit r s →
        Letac.First.digit t w →
          m = 1 ∨ m = -1 ∨ m = 2 →
            ↑m * x = ↑t - 2 * ↑r →
              ↑m * y = ↑w - 2 * ↑s → x ≠ 0 ∨ y ≠ 0 → ∃ i j, 2 * x = ↑i ∧ 2 * y = ↑j ∧ Letac.First.listed i j := by
  sorry

theorem Letac.First.early :
    ∀ (r s t w : ℤ),
      Letac.First.digit r s → Letac.First.digit t w → r ≠ t ∨ s ≠ w → Letac.First.listed (2 * (r - t)) (2 * (s - w)) := by
  sorry

theorem Letac.First.doubleDifference :
    ∀ (x b c : ℤ), b = 0 ∨ b = 1 → c = 0 ∨ c = 1 → b - c = 2 * x → x = 0 := by
  sorry

theorem Letac.First.boundary :
    ∀ (x y : ℕ → ℝ) (f e n : ℕ),
      0 < f →
        f < e →
          (∀ i < f, x i = 0) →
            (∀ i < f, y i = 0) →
              (∀ i < e, ¬f ∣ i → x i = 0) →
                (∀ i < e, ¬f ∣ i → y i = 0) →
                  ¬f ∣ n → n ≤ e + f → Letac.First.cross x y n = if n = e + f then x e * y f + x f * y e else 0 := by
  sorry

end