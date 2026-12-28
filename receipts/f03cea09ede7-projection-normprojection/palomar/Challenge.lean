module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt f03cea09ede7; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Letac.Projection.normProjection :
    ∀ (D d R G h N : ℤ),
      2 * h * N = (D - d) * (d + R) + (G + d + R - D) * d → d * G = 2 * h * N - D * R := by
  sorry

theorem Letac.Projection.singular :
    ∀ (D d R h N T : ℤ), D ≠ 0 → d * 0 = 2 * h * N - D * R → 4 * h * N = T * D → 2 * R = T := by
  sorry

theorem Letac.Projection.centeredTrace :
    ∀ (M W A T h D d R g b C : ℝ),
      2 * h * M = h * (W + T - A) * (D / 2 + T - 1) - h * W * (2 * T - 1) + g * (d + R) + C →
        h * M = h * (W + A) * (D / 2 + T - 1 + R) - h * (T - 1) * W - T * b - C →
          (2 * h * (W + A) - g) * (D + 4 * R) =
            (-2 * h * (2 * A - T) - g) * D - 4 * h * (W + 3 * A - T) * (T - 1) - 4 * h * W + 4 * g * d + 8 * T * b + 12 * C := by
  sorry

theorem Letac.Projection.rowBase :
    ∀ (d D T W m p r z h Q : ℝ),
      d ≠ 0 →
        2 * d * r = (D - d) * D - 2 * d * (D - d + h * z) + 2 * T * (D - d) + 4 * (T - 1) - 4 * (W + m) + 2 * d * (p - 1) →
          2 * d * (Q + 3 * D / 2 + T + 1) = D ^ 2 + 2 * T * D + 4 * (T - 1) - 4 * (W + m) → r - p = Q + d - h * z := by
  sorry

theorem Letac.Projection.rowTrace :
    ∀ (h W T A M D d z Q E J B : ℝ),
      M = E + (2 * A - T) * (Q + d - h * z) + (A - T) * (D - d + 1) + J + B * z - (T + D - d + h * z) * W →
        (h * (2 * A - T + W) - B) * z = E + (2 * A - T) * Q + (A - T) * (D + 1) + J - (T + D) * W - M + (A + W) * d := by
  sorry

theorem Letac.Projection.jointTrace :
    ∀ (h W T A M D d R z Q E J B l G C g c K : ℝ),
      h * z = G + d + R - D + h * l →
        (h * (K + W) - B) * z = E + K * Q + (A - T) * (D + 1) + J - (T + D) * W - M + (A + W) * d →
          4 * h * M = h * W * (D - 2 * T) + 2 * (C + g * (d + R) - (A - T) * h * c) →
            K = 2 * A - T →
              (h * (K + W) - B) * G =
                h * (E + K * (Q + D - R - h * l) + (A - T) * (D + 1) + J - W * (T / 2 + (D + 4 * R) / 4 + h * l)) +
                      B * (R - D + h * l) -
                    (C + g * R - (A - T) * h * c) / 2 +
                  (-h * (A - T) + B - g / 2) * d := by
  sorry

theorem Letac.Projection.scaledStrip :
    ∀ (S U T h W M N b H L A c d m u σ κ : ℝ),
      h * W = T * U - b →
        h * m = h * u - H * S →
          M = N * S + κ →
            S = U + σ →
              3 * h * M = (L - T) * (h * W) + h * T * c - T * (h * m) - 4 * H - h * A * d →
                (T * (L + H - T) - 3 * h * N) * S =
                  b * (L - T) + T * (L - T) * σ - h * T * c + 4 * H + h * A * d + 3 * h * κ + T * h * u := by
  sorry

theorem Letac.Projection.affineStrip :
    ∀ (U T h W M N b H L A c d m u σ j : ℝ),
      h * W = T * U - b →
        h * m = h * u - H * (U + σ) →
          M = N * U + j →
            3 * h * M = (L - T) * (h * W) + h * T * c - T * (h * m) - 4 * H - h * A * d →
              (T * (L + H - T) - 3 * h * N) * U =
                T * h * u - T * H * σ + 3 * h * j + b * (L - T) - h * T * c + 4 * H + h * A * d := by
  sorry

theorem Letac.Projection.deltaNorm :
    ∀ (h M N a W T D C g H A c δ κ : ℝ),
      a * M = N + a * κ →
        δ = h * W * a - T →
          4 * h * M = h * W * (D - 2 * T) + 2 * (C + g * H - (A - T) * h * c) →
            4 * h * N - T * D = δ * (D - 2 * T) - 2 * T ^ 2 + 2 * a * (C + g * H - (A - T) * h * c) - 4 * h * a * κ := by
  sorry

theorem Letac.Projection.smallNegative :
    ∀ (q q₁ M : ℤ), 97 ≤ max q q₁ → q₁ ≤ 2 * q → -51 ≤ 2 * M → M ≤ 42 - 2 * q → False := by
  sorry

theorem Letac.Projection.smallPositive :
    ∀ (N M : ℤ), 100 ≤ N → 2 * N - 2 ≤ M → 2 * M ≤ 59 → False := by
  sorry

theorem Letac.Projection.yCorrection :
    ∀ (d y W m T L c : ℝ),
      2 * c = L + d + 2 * (T - 1) →
        -2 * m + 2 * (-W + T - 1) = -d * y - L * (1 + c) → 2 * (m + W) - (L + 2) * c = d * (y - 1) := by
  sorry

theorem Letac.Projection.rowFromY :
    ∀ (D d W m T p r z h y : ℝ),
      2 * (m + W) - (D - d + 2) * (D / 2 + T - 1) = d * (y - 1) →
        y = p - r - (D - d) - 1 - h * z →
          2 * d * r = (D - d) * D - 2 * d * (D - d + h * z) + 2 * T * (D - d) + 4 * (T - 1) - 4 * (W + m) + 2 * d * (p - 1) := by
  sorry

theorem Letac.Projection.finalFirst :
    ∀ (y i p j J r z : ℤ),
      2 * (-29 + 1) - (-40 + 2) * -19 = 2 * (y - 1) →
        0 ≤ i →
          0 ≤ p →
            0 ≤ j →
              j ≤ 1 →
                -1 ≤ J →
                  z = 189 - j →
                    i + p = 3 * z + j - 565 →
                      r = p - y + 39 - z → -25 = i + 3 * r - 39 + 5 - 3 * j - 2 * J - 3 * z - (1 - 40 + z) → False := by
  sorry

theorem Letac.Projection.finalSecond :
    ∀ (y i p j J r z : ℤ),
      2 * (-96 + 10) - (-32 + 2) * -14 = 4 * (y - 1) →
        0 ≤ i →
          0 ≤ p →
            0 ≤ j →
              j ≤ 1 →
                -1 ≤ J →
                  z = 61 - j →
                    i + p = 12 * z + j - 724 →
                      r = p - y + 31 - z → -96 = i + 3 * r - 31 + 5 - 3 * j - 2 * J - 3 * z - 10 * (1 - 32 + z) → False := by
  sorry

theorem Letac.Projection.finalThird :
    ∀ (y i p j J r z : ℤ),
      2 * (-11 + 2) - (-15 + 2) * -6 = y - 1 →
        0 ≤ i →
          0 ≤ p →
            0 ≤ j →
              j ≤ 1 →
                -1 ≤ J →
                  z = 49 - j →
                    i + p = 3 * z + j - 145 →
                      r = p - y + 14 - z → -14 = 2 * i + 2 * r + 4 - 2 * j - 2 * J - 2 * z - 2 * (2 - 15 + z) → False := by
  sorry

end