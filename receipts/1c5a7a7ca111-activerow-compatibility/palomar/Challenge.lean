module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 1c5a7a7ca111; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Letac.ActiveRow.compatibility :
    ∀ (T A h k p y G Z F P B E₁ E₂ E₃ : ℝ),
      h + k = 3 →
        3 * Z = T * P + F + 4 * B - 4 * T ^ 2 + E₁ →
          Z + T * P = -F + 8 * h * (A - T) * p + 8 * (2 * A - T) + 4 * B - 4 * T ^ 2 + E₂ →
            Z = 2 * B + 2 * A + T * (G - 2 * T) + 2 * (A - T) * (y - k * p) + E₃ →
              4 * (T * G - 2 * (A - T) * (1 + 3 * p - y)) = E₁ + E₂ - 4 * E₃ := by
  sorry

theorem Letac.ActiveRow.traceGap :
    ∀ (A T G p y : ℝ),
      A ≤ T → 1 ≤ T → 1 ≤ G → 0 ≤ p → y ≤ 1 → 1 ≤ T * G - 2 * (A - T) * (1 + 3 * p - y) := by
  sorry

theorem Letac.ActiveRow.lastGap :
    ∀ (G p y : ℝ), p ≤ 1 → 0 ≤ y → G = 2 * (1 + 3 * p - y) → G ≤ 8 := by
  sorry

theorem Letac.ActiveRow.activeCount :
    ∀ (k h I e d c R R' R₁ z z' z₁ p₁ r₁ : ℝ),
      R' + h * z' = R + h * z →
        R₁ - k * R' = -h * (z₁ - k * z') + e + h * (d - c) + I →
          R₁ = r₁ - p₁ → r₁ - p₁ = k * R - h * (z₁ - k * z) + e + h * (d - c) + I := by
  sorry

theorem Letac.ActiveRow.normShift :
    ∀ (k h L q q₁ N d t : ℝ),
      2 * h * N = L * (q₁ - k * q) + h * q * d → t = k * (L + 1) - h * d → q₁ * L = q * (t - k) + 2 * h * N := by
  sorry

theorem Letac.ActiveRow.negativeDivisor :
    ∀ (d R h z L w m T : ℝ),
      d < 0 →
        m + w ≤ -1 →
          (L + 2) * (L + 2 * (T - 1)) ≥ -1 →
            d * (2 * (R + h * z) + L + 2) = (L + 2) * (L + 2 * (T - 1)) - 4 * (w + m) → 2 * (R + h * z) + L + 2 < 0 := by
  sorry

theorem Letac.ActiveRow.shiftedRatio :
    ∀ (q j t L k E v u : ℝ),
      0 ≤ t →
        0 ≤ k →
          v * j ≤ 4 * q →
            4 * q ≤ u * j →
              j * L = q * (t - k) + j * E → 0 < j → v * t - u * k + 4 * E ≤ 4 * L ∧ 4 * L ≤ u * t - v * k + 4 * E := by
  sorry

theorem Letac.ActiveRow.elimination :
    ∀ (a b x u v : ℝ), 0 < a → b < 0 → 0 ≤ a * x + u → 0 ≤ b * x + v → 0 ≤ a * v - b * u := by
  sorry

theorem Letac.ActiveRow.exceptional :
    ∀ (q j L d N M D δ E : ℝ),
      D = L - 2 * q →
        δ = d - L - 2 * (j - q) →
          6 * M = L - 3 * d - E → 4 * N = L * (j - q) + 2 * q * d → 6 * q * M = -D * (q - j) - q * δ - q * E - 4 * N := by
  sorry

theorem Letac.ActiveRow.exceptionalBound :
    ∀ (M N : ℝ), 6 * |M| ≤ |M| + 77 + 4 * |N| / 97 → 3 * |N| ≤ |M| + 2 → |M| < 16 := by
  sorry

theorem Letac.ActiveRow.exceptionalIntegers :
    ∀ (N M : ℤ),
      N ≠ 0 →
        -15 ≤ M ∧ M ≤ 15 →
          0 < N ∧ 341 * N - 7 < 100 * M ∧ 100 * M < 346 * N - 5 ∨ N < 0 ∧ 346 * N - 7 < 100 * M ∧ 100 * M < 341 * N - 5 →
            False := by
  sorry

theorem Letac.ActiveRow.combine :
    ∀ (u v f g l w X Y : ℝ),
      0 ≤ u →
        0 ≤ v →
          0 ≤ f →
            0 ≤ g →
              Y ≤ 0.36 * v + 0.34 * g + 0.8 →
                3 * X ≥ 0.50 * u - 1.05 * v + 0.92 * f - g - 2.3 - 2e-3 * Y →
                  X ≤ -0.23 * u + 1.16 * v - 0.92 * l + w + 0.24 * f + 7.2 + 0.12 * Y →
                    w ≤ 2 → 0.39 * u + 66e-3 * f + 0.92 * l ≤ 1.56 * v + 0.38 * g + 10.2 := by
  sorry

theorem Letac.ActiveRow.ratioCap :
    ∀ (v j q : ℝ), 2 ≤ j → q ≤ 3 * j + 1 → v * (j - 1.44) ≤ 4.72 * q + 3.2 → v ≤ 65 := by
  sorry

theorem Letac.ActiveRow.switchedTrace :
    ∀ (T A I h W B a a' p p' r r' j j' z z' : ℝ),
      T * (1 - (I + 2)) + h * (A + W) = 2 * A - T - B →
        z' - z = j - j' →
          a' + p' - (a + p) = (I + 2) * (z' - z) + j' - j →
            r' - p' - (r - p) = -h * (z' - z) →
              T * (a' - a) + (A + W) * (r' - r) - W * (p' - p) = (2 * A - T - B) * (j' - j) + (A - T) * (p' - p) := by
  sorry

theorem Letac.ActiveRow.generalDifference :
    ∀ (e h T A B I W L d c H m M dz dj di dp dr G : ℝ),
      h = 2 - e →
        h * W = I * T + e * A - B →
          2 * c = L + d + 2 * (T - 1) →
            3 * h * M = h * (L - T) * W + h * T * (c - m) - 4 * H - h * A * d →
              dz = H - e - dj →
                di + dp = (I + 2) * dz + dj + h * m - 1 →
                  dr = dp - h * dz + e + h * (d - c) + I →
                    G = T * di + (A + W) * dr - W * (dp + I + e) + h * ((T - 1) * W + M) →
                      2 * G =
                        2 *
                            ((B + 2 * T - 2 * A - 4) * H - (B + T - 2 * A) * (e + dj) - T * (1 + e) + A * (e + I) +
                              (A - T) * (dp - h * c)) +
                          h * (W * (L + d - 2 * T) - 4 * M) := by
  sorry

theorem Letac.ActiveRow.cancellation :
    ∀ (J J₀ J₁ T A B k j j' j₁ p p' p₁ h c E : ℝ),
      J = J₀ + (2 * A - T - B) * (j' - j) + (A - T) * (p' - p) →
        J₁ - k * J = E - (B + T - 2 * A) * (j₁ - k * j') + (A - T) * (p₁ - k * p' - h * c) →
          J₁ = k * J₀ + (B + T - 2 * A) * (k * j - j₁) + E + (A - T) * (p₁ - k * p - h * c) := by
  sorry

end