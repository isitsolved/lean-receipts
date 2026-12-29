module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2ff515ec3e90; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Letac.Early.mixedParity :
    ∀ (T m i v g k n : ℤ),
      T = 1 ∨ T = 2 → 2 * k = m * T + i → 4 * n = m ^ 2 * T + 2 * m * i + 4 * v * g → 2 ∣ m ∧ 2 ∣ i := by
  sorry

theorem Letac.Early.changedRow :
    ∀ (a y A B C d V v t u E G : ℝ),
      a ^ 3 = A + B * a + C * a ^ 2 + d * y →
        a * y = u + v * a + t * a ^ 2 + V * y →
          a * (1 - a * (1 - a) - E * a - G * (1 - a)) + a * (1 - 2 * a * (1 - a) - y) + (1 - a) * y =
            3 * A - 2 * u + (2 - G + 3 * B - 2 * v) * a + (-3 - E + G + 3 * C - 2 * t) * a ^ 2 + (3 * d + 1 - 2 * V) * y := by
  sorry

theorem Letac.Early.squareDivisor :
    ∀ (V C t b A l M N d u v k : ℤ),
      d * t = V * C - b - l →
        d * v = V * b + M - A →
          d * u = V * A - N →
            u + V * v + (d * t + V ^ 2) * t = d * k → d ^ 2 ∣ V ^ 4 - (C + V) * V ^ 3 + l * V ^ 2 - M * V + N := by
  sorry

theorem Letac.Early.polynomialDivisor :
    ∀ (n t a b c j k l m H L : ℤ),
      n ∣ a * t ^ 2 + b * t + c →
        n ∣ j * t ^ 3 + k * t ^ 2 + l * t + m →
          H = l * a ^ 2 - k * b * a + j * (b ^ 2 - a * c) →
            L = m * a ^ 2 - k * c * a + j * b * c → n ∣ L ^ 2 * a - H * L * b + H ^ 2 * c := by
  sorry

theorem Letac.Early.affineSquare :
    ∀ (d V M w x y T l N : ℤ),
      d ^ 2 ∣ V * M - V ^ 4 + T * V ^ 3 - l * V ^ 2 - N →
        have v := w * V - x * d;
        have m := w * M - y * d;
        d ^ 2 ∣
          w ^ 2 * v * m - v ^ 4 + T * w * v ^ 3 - l * w ^ 2 * v ^ 2 - w ^ 4 * N +
            d * (w ^ 2 * (v * y + m * x) - 4 * v ^ 3 * x + 3 * T * w * v ^ 2 * x - 2 * l * w ^ 2 * v * x) := by
  sorry

theorem Letac.Early.thirdProjection :
    ∀ (L H P D a b c u l h p d l₁ h₁ p₁ d₁ e X Y : ℝ),
      a + b = 1 →
        l * a + h * b + p * c + d * u + X = 1 →
          l₁ * a + h₁ * b + p₁ * c + d₁ * u + X + Y = 1 →
            L = 1 + e * (l - 1) + 3 * (l₁ - l) →
              H = 1 + e * (h - 1) + 3 * (h₁ - h) →
                P = e * p + 3 * (p₁ - p) → D = e * d + 3 * (d₁ - d) → L * a + H * b + P * c + D * u + e * X + 3 * Y = 1 := by
  sorry

theorem Letac.Early.shiftedBound :
    ∀ (i r z i₁ T B V K K₁ D M m n q Q α : ℤ),
      n = r - z →
        m = i + z - 1 →
          (4 - T) * q = 4 - 3 * K + 2 * T * i + 2 * B * r + (B - T) * z →
            n * Q = (V - 1) * m + D →
              n * α = V * (q - 1) + D + M →
                K₁ = 3 * K - 3 * T + T * Q - (4 - T) * α + V * B + (B - T) * (3 * i - 3 + 2 * Q - i₁) →
                  (B * r + (3 * T - 2 * B) * i - 3 * K + 2 * B) * V =
                    n * (3 * K - 3 * T - K₁ + (B - T) * (3 * i - 3 - i₁)) - (2 * B - T) * m + (2 * B - 4) * D - (4 - T) * M := by
  sorry

theorem Letac.Early.fourthProjection :
    ∀ (R₀ R₁ l k d V Q ac aw bu count : ℤ),
      R₀ + ac = 1 →
        R₁ + ac + aw + bu = 1 →
          bu = 1 - V - Q →
            count + l * ac + k * aw + (k - d) * bu = 1 → count = 1 + (R₀ - 1) * l + (R₁ - R₀) * k + d * (1 - V - Q) := by
  sorry

theorem Letac.Early.repeatedTriple :
    ∀ (m n α V P P₁ p s j E I θ : ℤ),
      P = p - s - 2 * (m + 1 - j - s) →
        P₁ = 3 * P + 2 * E + I - 2 * θ →
          0 ≤ 1 + 3 * (3 * m + 1 + 2 * α - (m + 1)) →
            0 ≤ 1 + 3 * (3 * m + 1 + 2 * α + 3 * n - 1 + 2 * V - (m + 1 + n)) →
              0 ≤ 3 * (P₁ - P) + 2 * (1 + 3 * (3 * m + 1 + 2 * α - (m + 1))) →
                0 ≤ m + α ∧ 1 ≤ m + n + α + V ∧ 2 * (θ - 2 * α) ≤ 2 * (p + s + 2 * j + E - 2) + I := by
  sorry

theorem Letac.Early.fourthCost :
    ∀ (n h E A I i p N Δ θ K C L U : ℤ),
      C = 2 * A - 2 * E + 2 - K →
        n = h + N →
          4 * n * I = 2 * U * n - L * h + C - 2 * K + 4 * i →
            4 * n * Δ = 8 * (n - h) * (h + 1) + 4 * i - 2 * U * n + L * h - 5 * C - 2 * K + 16 →
              Δ = 2 * (E + p) + I - 2 * θ → n * (θ - I - p) - p = n * E - N * (h + 1) - i - p + A - E - 1 := by
  sorry

theorem Letac.Early.fourthBudgetCost :
    ∀ (J n k₄ q p P Δ : ℤ),
      0 ≤ Δ → 0 ≤ q → 11 * Δ ≤ 10 * (p - 2) → P + (p - 2) * q ≤ k₄ * Δ → 10 * k₄ ≤ 10 * (J - n) + 11 * q → P ≤ (J - n) * Δ := by
  sorry

theorem Letac.Early.quotientResidue :
    ∀ (V T l M N n b k m α : ℤ),
      0 < n →
        n ^ 2 * b = V ^ 4 - T * V ^ 3 + l * V ^ 2 - M * V + N →
          n * k = V ^ 3 - T * V ^ 2 + l * V - M - m → n * α = V * m + N → n * b = V * k + α := by
  sorry

theorem Letac.Early.roundingDivisor :
    ∀ (V T N n b k m α : ℤ),
      n * b = V * k + α → n * α = V * m + N → V ∣ b * (2 * N + T * V) - 2 * (α - V) ^ 2 := by
  sorry

theorem Letac.Early.lastTrace :
    ∀ (V T A B E L K M N U Z n m s z Q α : ℤ),
      T * (Z - E) = K - U * n - M - L * V - T * E - (A - T) * s - (B - T) * z →
        n * Q = (V - 1) * (Z - E) + N - M - L →
          n * α = V * m + N →
            L = T * E - A →
              2 * M = T * E - K - (4 - T) * m + (A - T) * s + (B - T) * z - (T + V) * L →
                n * (T * Q - (4 - T) * α + V * U) =
                  n * U + (V - T + 1) * M + V * ((T - 1) * L + 2 * (K - A) - 2 * (A - T) * s - 2 * (B - T) * z) - T * L +
                            T * E -
                          K +
                        (2 * T - 4) * N +
                      (A - T) * s +
                    (B - T) * z := by
  sorry

theorem Letac.Early.lastShift :
    ∀ (V T A B K E L M N U m n s z j s₁ z₁ j₁ K₁ α Q : ℤ),
      U = B + 2 * L →
        L = T * E - A →
          m = j + s + z - 1 →
            s₁ + z₁ + j₁ = 3 * m + 1 + 2 * α →
              n * α = V * m + N →
                K₁ =
                    3 * K - T * (1 + 2 * E) + T * Q - (4 - T) * α + V * U + (A - T) * (s₁ - 3 * s) +
                      (B - T) * (z₁ - 3 * z) →
                  n * (T * Q - (4 - T) * α + V * U) =
                      n * U + (V - T + 1) * M + V * ((T - 1) * L + 2 * (K - A) - 2 * (A - T) * s - 2 * (B - T) * z) -
                                  T * L +
                                T * E -
                              K +
                            (2 * T - 4) * N +
                          (A - T) * s +
                        (B - T) * z →
                    n * (K₁ - 3 * K + T - B + 2 * A - (A - T) * (3 * j - j₁ - 2)) =
                      (V - T + 1) * M + V * ((T - 1) * L + 2 * (K - A) + 2 * (A - T) * (j - 1)) - T * L + T * E - K +
                            (2 * A - 4) * N +
                          (A - T) * (m + 1 - j) +
                        (B - A) * (n * (z₁ - 3 * z) - (2 * V - 1) * z) := by
  sorry

theorem Letac.Early.lastChange :
    ∀ (V T L E U m n p j z z₁ j₁ p₁ θ α I M N : ℤ),
      T * n * θ = T * V ^ 2 - (T ^ 2 - T - 2 * L) * V + 3 * M + n * U + 4 * m →
        n * α = V * m + N →
          V = T - E - p + m - j + z →
            z₁ - 3 * z = p₁ - 3 * p - 2 * α - 3 * j + j₁ + 2 - 2 * E - I + 2 * θ →
              T * (n * (z₁ - 3 * z) - (2 * V - 1) * z) =
                n * (T * (p₁ - 3 * p - 3 * j + j₁ + 2 - 2 * E - I) + 2 * U) + 2 * V * (T - T * E - T * p - T * j + 2 * L) +
                        6 * M +
                      8 * m -
                    2 * T * N +
                  T * z := by
  sorry

end