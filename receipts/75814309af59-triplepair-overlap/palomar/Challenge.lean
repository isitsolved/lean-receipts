module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 75814309af59; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Letac.TriplePair.overlap :
    ∀ (f g r : ℤ), f = 0 → g ≤ 1 → 0 ≤ r → r = f + g - 2 → False := by
  sorry

theorem Letac.TriplePair.negDigit :
    ∀ (q j s w : ℤ), q = 0 → 0 ≤ j → 0 ≤ s → 0 ≤ w → s + 2 * w = 2 * q - j + 1 - 2 → False := by
  sorry

theorem Letac.TriplePair.posDigit :
    ∀ (u t v z : ℤ),
      0 ≤ u → u ≤ t → 0 ≤ v → 0 ≤ z → v + z ≤ 1 → v + 2 * z = 2 * t - u + 2 → u = 0 ∧ t = 0 ∧ v = 0 ∧ z = 1 := by
  sorry

theorem Letac.TriplePair.order :
    ∀ (m a b : ℤ), 0 ≤ m → m = 1 + 3 * (b - a) → a ≤ b := by
  sorry

theorem Letac.TriplePair.countBound :
    ∀ (i j r R s S D p T q : ℤ),
      0 ≤ i →
        j ≤ 1 →
          0 ≤ r →
            r ≤ 1 →
              0 ≤ R →
                R ≤ 1 →
                  0 ≤ s →
                    0 ≤ S →
                      0 ≤ p →
                        1 ≤ T →
                          q ≤ 1 →
                            i + r ≤ j + R + D →
                              2 * q = 2 * p + 4 * T - 6 + s + S + R - 3 * r + 4 * D → -2 ≤ D ∧ D ≤ 1 ∧ 2 * p + s + S ≤ 11 := by
  sorry

theorem Letac.TriplePair.endDifference :
    ∀ (a T l M N : ℝ),
      a ^ 4 - T * a ^ 3 + (l + T - 1) * a ^ 2 - M * a + N = 0 →
        l - M + N = (1 - a) * ((1 + a) * l + a ^ 2 * (a + 1 - T) - M) := by
  sorry

theorem Letac.TriplePair.lowerK :
    ∀ (H d T P p j k D : ℝ),
      7 ≤ H →
        1 ≤ d →
          1 ≤ T →
            -1 ≤ P →
              0 ≤ p →
                j ≤ 1 →
                  0 ≤ k →
                    0 ≤ D →
                      4 * (H + d - 1) - 2 * D ≤
                        (H + d + 2 * T - 3 + P + 1) * (H + P - 2) + 2 + 2 * d * p - 2 * (j - k) + 2 * P * D := by
  sorry

theorem Letac.TriplePair.largeDelta :
    ∀ (H d D B l b : ℝ),
      7 ≤ H →
        1 ≤ d →
          0 ≤ D →
            0 ≤ l →
              0 < b →
                b ≤ 1 / 10 →
                  4 * (H + d - 1) - 2 * D ≤ 8 * B - 4 * l → 3 * B ≤ b * (5 + 2 * d - (H - 2) * D) → 2 * (H + d - 1) < D := by
  sorry

theorem Letac.TriplePair.largeZ :
    ∀ (r d D z : ℝ), 2 * d + 2 ≤ r → 1 ≤ d → 0 ≤ D → (r - 2) * D ≤ 2 * d * z → D ≤ z := by
  sorry

theorem Letac.TriplePair.nonnegative :
    ∀ (r z D l V T : ℝ),
      r ≤ 3 * D - 1 →
        15 ≤ D → 0 ≤ l → 14 ≤ V → 1 ≤ T → D ≤ z → 3 * z * (4 * l + V - 4) ≤ (4 * r + 4 - 2 * T) * l + V * D / 2 + 33 → False := by
  sorry

theorem Letac.TriplePair.shift :
    ∀ (L A l d H p p' T M : ℝ),
      have L' := L + 2 * d * (A - l) + l * (p' - H - p + 2 - 2 * T) + 2 * M;
      L' - 2 * l - L = 2 * d * A - (H + p - p' + 2 * d + 2 * T) * l + 2 * M := by
  sorry

theorem Letac.TriplePair.errorBound :
    ∀ (A T L s a E : ℤ),
      1 ≤ A ∧ A ≤ 2 →
        1 ≤ T ∧ T ≤ 2 →
          1 ≤ L ∧ L ≤ 5 → -1 ≤ s ∧ s ≤ 1 → a = 0 ∨ a = 4 - T → E = a + s - L ∨ E = -A + s → -6 ≤ E ∧ E ≤ 3 ∧ (a = 0 → E ≤ 0) := by
  sorry

theorem Letac.TriplePair.positiveB :
    ∀ (Q d T n b A E g B : ℝ),
      6 ≤ Q →
        1 ≤ d →
          1 ≤ T →
            1 ≤ n →
              0 < b →
                1 ≤ A → E ≤ 3 → -1 ≤ g → 2 * B = b * ((Q + 2 * d + 2 * T - 4 + 2 * b) * n + 2 * d * A - E + 2 * g) → 0 < B := by
  sorry

theorem Letac.TriplePair.growth :
    ∀ (D d Q n V C : ℝ),
      0 ≤ D →
        1 ≤ d →
          6 ≤ Q →
            1 ≤ n → 10 ≤ V → -9 ≤ C → (0 < D → 0 ≤ C) → (4 * D - 4 * d - Q - 4) * n = V * D + C → 4 * d + Q + 4 < 4 * D := by
  sorry

theorem Letac.TriplePair.factor :
    ∀ (r d Q n A : ℝ),
      (r - 1) * ((4 * d + Q + 4) * n + 4 * d * A - 4) - d * ((2 * r + 2 + Q + 2 * d) * n + 2 * A * (r + 1 + d) + 8) =
        (r - 1 - d) * (2 * d + Q + 4) * n + 2 * d * A * (r - 3 - d) - 4 * (r - 1) - 8 * d := by
  sorry

theorem Letac.TriplePair.negative :
    ∀ (r d Q n A D z W : ℝ),
      3 * d + 11 ≤ r →
        1 ≤ d →
          6 ≤ Q →
            1 ≤ n →
              1 ≤ A →
                0 < D →
                  0 < 2 * d * z - (r - 1) * (1 + D) →
                    (4 * d + Q + 4) * n + 4 * d * A - 4 ≤ D * W →
                      2 * z * W ≤ (2 * r + 2 + Q + 2 * d) * n + 2 * A * (r + 1 + d) + 8 → False := by
  sorry

end