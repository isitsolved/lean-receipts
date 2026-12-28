module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 7c091a5a7c3a; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Letac.Opposite.cubic :
    ∀ (d c m T W M A L E : ℝ),
      2 * c = L + d + 2 * (T - 1) →
        d * (4 - A - W) = -4 * E - T * m + (1 + c) * (T - 2 * W) - (T - 3 * (T - 2) - 3 * T * W + 3 * M) →
          3 * M = (T - L) * W + T * (c - m) + 3 * (T - 2) - (4 - A) * d - 4 * E := by
  sorry

theorem Letac.Opposite.fourth :
    ∀ (t v e U L i j r s z p mu nu : ℝ),
      i * (1 - t) + j * t + r * (t ^ 2 - v) + s * v + z * (1 - U * t + 2 * t ^ 2 - e * (t ^ 2 - v)) + p * t * (1 - t) +
                  mu * (1 - t) * v +
                (mu + e * nu + L) * t * (t ^ 2 - v) +
              nu * (1 - t) * (1 - U * t + 2 * t ^ 2 - e * (t ^ 2 - v)) +
            (t ^ 2 - v) * v =
          1 →
        (t ^ 2 - v) * v + L * t * (t ^ 2 - v) =
          1 -
                (i * (1 - t) + j * t + r * (t ^ 2 - v) + s * v + z * (1 - U * t + 2 * t ^ 2 - e * (t ^ 2 - v)) +
                  p * t * (1 - t)) -
              mu * ((1 - t) * v + t * (t ^ 2 - v)) -
            nu * ((1 - t) * (1 - U * t + 2 * t ^ 2 - e * (t ^ 2 - v)) + e * t * (t ^ 2 - v)) := by
  sorry

theorem Letac.Opposite.fourthDivisor :
    ∀ (d D p₀ p₁ p₂ Z f : ℤ),
      -2 * d * Z = p₀ - D * p₁ + D ^ 2 * p₂ - p₂ ^ 2 * d → f = d * (p₀ - D * p₁ + D ^ 2 * p₂) → d ^ 2 ∣ f := by
  sorry

theorem Letac.Opposite.removeM :
    ∀ (D T C M d E r s : ℤ),
      -4 * E = d * r + D ^ 3 + 2 * T * D ^ 2 + 4 * C * D + 8 * M →
        -4 * D ^ 3 - 6 * T * D ^ 2 - 8 * C * D - 8 * M = d * s → 3 * D ^ 3 + 4 * T * D ^ 2 + 4 * C * D - 4 * E = d * (r - s) := by
  sorry

theorem Letac.Opposite.eliminateLimit :
    ∀ (K P u m R X Y T : ℝ),
      2 * u = P - K →
        2 * m = K * R ^ 2 - P * R - 2 * T * X →
          6 * m = P * R - K + 2 * T * Y → 2 * m = u * (R + 1) → X + R * Y = 0 → u * (R ^ 2 - 1) = 0 := by
  sorry

theorem Letac.Opposite.diagonalInteger :
    ∀ (d L x T c m W y : ℤ),
      d * (y - 1) = 2 * (m - W - T + 2) - (L + 2) * c →
        2 * c = L + d + 2 * (T - 1) → x = L - d → d ∣ x ^ 2 + 2 * T * x + 8 * T - 12 + 4 * W - 4 * m := by
  sorry

theorem Letac.Opposite.finalLimit :
    ∀ (n a h b M m p : ℝ),
      3 ≤ a →
        0 < b →
          0 < h →
            0 < n →
              6 * p ≤ n →
                M = a * b - p →
                  2 * a * m = (2 - a) * n + 4 * a * b - 3 * a * M → 8 * h * a * m = (4 * h + 8 * a) * n → False := by
  sorry

theorem Letac.Opposite.auxiliaryBound :
    ∀ (S U L d T E p z i c r s : ℝ),
      2 * c = L + d + 2 * (T - 1) →
        i ≤ 1 →
          z + i = -2 - 6 * E →
            r + 2 * z = p + 3 * (2 * c - U) →
              s + 2 * z = p + 3 * (2 * c - 2 * d - U) →
                0 ≤ r → 0 ≤ s → p < 3 * U - 2 * S + 1 → 2 * S - 7 - 12 * E < 3 * (L - |d| + 2 * T - 2) := by
  sorry

theorem Letac.Opposite.positiveJoint :
    ∀ (x d e a m M i I z n q b p s j : ℝ),
      d * q = (x + d) * e - 2 * n →
        d * b = (x + d) * m - 2 * e + 2 * M →
          d * (2 * s + x + d + 2 + 4 * (q + 1 - i) - 2 * p) = (x + d) ^ 2 + 4 * (x + d) + 4 + 4 * a - 4 * m →
            4 * s = M - (a + 1) * (x + d + 2) + 2 * b + 2 * p + (4 * a - 8) * (q + 1 - i) + 4 - 2 * j →
              2 * M = -(1 + a) * (x + 2 * d - 4 * e) + z - 2 * a * (1 + I) →
                4 * m = (a + 5) * x + 4 * (a + 1) * d - (12 * a + 4) * e + (6 * I + 10) * a + 4 - 3 * z →
                  (1 + a) * x * (x + 2 * d - 4 * e) =
                    d * ((-4 * I + 8 * i - 20) * a + 4 * j - 8 + 2 * z + 4 * p) + x * ((-6 * I - 10) * a - 4 + 3 * z) +
                            (32 * a + 8) * e -
                          16 * a * (1 + I) +
                        16 * n * a +
                      8 * z := by
  sorry

theorem Letac.Opposite.positiveRounding :
    ∀ (a n e k t c y m d u M : ℝ),
      t ≠ 0 →
        k = t * c →
          u = 4 * (e ^ 2 - n * m - e * k) →
            (a - 1) * y = 3 * n - 2 * e + t * (2 * (a + 1) + 4 * e - 2 * m - 3 * k - (a + 1) * d) →
              2 * m = y + t * (2 * d * M + 4 - 2 * t) →
                (a - 1) * (4 * e ^ 2 - u) = 2 * n * (3 * n - 2 * e) →
                  n * d * (a + 1 - 2 * (a - 1) * M) =
                    n * (2 * (a + 1) + 4 * e - 3 * k + (a - 1) * (4 - 2 * t)) - (4 * e ^ 2 - u) / 2 + 2 * e * k +
                      2 * (a - 1) * e * c := by
  sorry

theorem Letac.Opposite.zeroLift :
    ∀ (x d E n S t u m m' M c : ℝ),
      t * S = 1 →
        E = 3 * n →
          M = -n * S + t * c →
            3 * M = x - d + 2 + 4 * E - 2 * m →
              m = E * S + m' →
                2 * m' = t * (x + 2 * d * u + 4 - 2 * t) →
                  2 * m + 6 * M = E → d * (1 + 2 * u) + 2 - 3 * E - 2 * t + (6 - 3 * t) * c = 0 := by
  sorry

theorem Letac.Opposite.centralJoint :
    ∀ (x d T l q E N M m i p s b a w : ℝ),
      T * s =
          M - l * (x + d + 2) + (4 - 2 * T) * i + T * b + T * p + (-2 * T - 4 + 2 * l) * (q + 1 - i) + 6 - T + (2 - T) * l -
            2 * a →
        d * b = (x + d) * m - 2 * E + 2 * M →
          d * q = (x + d) * E + 2 * N →
            d * (2 * s + x + d + 2 + 4 * (q + 1 - i) - 2 * p) = (x + d) ^ 2 + 2 * T * (x + d) + 8 * T - 12 + 4 * l - 4 * m →
              3 * M = (T - x - d) * l + T * (x / 2 + d + T - 1 - m) + 3 * (T - 2) - T * d + 4 * E →
                2 * E = x + 2 * d + w →
                  (3 * M - T * l - 2 * T - w * l + 2 * l + 2) * x +
                                        d * (2 * M + 2 * T * i + 2 * a - w * l + 2 * i * l - 8 * i - 4) -
                                      2 * M * T +
                                    6 * M -
                                  4 * N * l +
                                8 * N +
                              2 * T ^ 2 +
                            T * w -
                          10 * T -
                        4 * w +
                      12 =
                    0 := by
  sorry

theorem Letac.Opposite.tieRounding :
    ∀ (d g q N b m M S k h w : ℝ),
      d * q = (d + 2 * g + w) * g + 2 * N →
        d * b = -(d + 2 * g + w) * m + 2 * g + 2 * M →
          m = -g * S + h → M = N * S + k → d * (q - g - g * b - q * m) = g * (w - 2 * k) + 2 * N * (1 - h) := by
  sorry

theorem Letac.Opposite.tailSquare :
    ∀ (x m M N C d : ℤ),
      d ∣ x ^ 2 + 4 * x + 4 * C - 4 * m →
        d ^ 2 ∣ x ^ 4 + 4 * x ^ 3 + 4 * C * x ^ 2 + 8 * M * x + 16 * N →
          d ^ 2 ∣ x ^ 2 * (8 * (m - C * d) - 4 * x - 4 * C) + 8 * M * x + 16 * N - 16 * (m - C * d - x - C) ^ 2 := by
  sorry

theorem Letac.Opposite.tailTransfer :
    ∀ (n M d J j x : ℤ),
      (n + 2) * M = d * J - 2 * (n - 1) ^ 2 + 4 * n * (n - 1) - 4 * n * d - 2 * n * x + 8 * n →
        j * d = (n - 1) * x - 2 * n → n + 2 ∣ (4 * j - 3 * (J + 8)) * x + 4 * (J + 8) - 10 * j := by
  sorry

theorem Letac.Opposite.tinyRound :
    ∀ (L d E M m t k S rho : ℝ),
      2 * m = -L - 2 * d + 4 * E + 6 - 3 * M →
        m + M = E / 2 →
          M = -E * S + k →
            m = E * S + t * (2 - t + (L + d) / 2 - d * rho) →
              k = t * (3 - t * (2 - t)) →
                S * t = 1 → t * (3 - t * (2 - t) + 5 - t - k / 2 - d / 2 + 3 * E / 2 - d * rho) = 0 := by
  sorry

end