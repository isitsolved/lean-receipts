module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt cd327b33feee; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Letac.TripleCount.poly

theorem Letac.TripleCount.firstProjection :
    ∀ (a u V i j r s z p U L y b₀ e q : ℝ),
      j + z = q + 1 →
        L = s + e * z - r - 1 →
          y = p - s - 2 * z →
            b₀ = i + p - U * z - j →
              u = V * a ^ 2 →
                i * a + j * (1 - a) + r * u + s * (a ^ 2 - u) + z * (1 - U * a + 2 * a ^ 2 - e * u) + p * a * (1 - a) +
                        a * (a ^ 2 - u) +
                      (1 - a) * u =
                    1 →
                  a * b₀ = -q + a ^ 2 * (y - a + (L + 2 * a) * V) := by
  sorry

theorem Letac.TripleCount.scalar :
    ∀ (L d b W T A M S a V g kap eta m N q : ℝ),
      b = 1 - a →
        m = -eta * S + g + a * ((L + d) / 2 + T - 1 - d * V) →
          3 * M = (L - T) * W + T * ((L + d) / 2 + T - 1 - m) - 4 * eta - A * d →
            M = N * S + kap →
              2 * N = L * eta + q * d →
                (2 * W + T * b) * L =
                    6 * N * S + d * (2 * A - T + T * a * (1 - 2 * V)) + 2 * T * W - 2 * T * (T - 1) * b + 2 * T * g +
                          6 * kap +
                        8 * eta -
                      2 * T * eta * S ∧
                  (2 * W + T * b - 3 * eta * S) * L =
                    d * (2 * A - T + T * a * (1 - 2 * V) + 3 * q * S) + 2 * T * W - 2 * T * (T - 1) * b + 2 * T * g +
                          6 * kap +
                        8 * eta -
                      2 * T * eta * S := by
  sorry

theorem Letac.TripleCount.secondCounts :
    ∀ (t y t₁ y₁ r p s r₁ p₁ s₁ h e k z z₁ c d I : ℤ),
      t = s + e * z - r →
        y = p - s - 2 * z →
          t₁ = s₁ + e * z₁ - r₁ →
            y₁ = p₁ - s₁ - 2 * z₁ →
              t₁ = k * t - h * d →
                y₁ = k * y - e + h * c - I →
                  h = 2 - e →
                    s₁ = p₁ - k * p + k * (s + 2 * z) - 2 * z₁ + e - h * c + I ∧
                      r₁ = p₁ - k * p + k * (r + h * z) - h * z₁ + e + h * (d - c) + I := by
  sorry

theorem Letac.TripleCount.shifts :
    ∀ (L d b m eta M S kap N q : ℝ),
      d * b = -L * m - 2 * (eta + M) →
        M = N * S + kap →
          2 * N = L * eta + q * d →
            d * (b + q * S) = -L * (m + eta * S) - 2 * (eta + kap) ∧
              2 * (N * b + q * M) = -L * (q * m - eta * b) - 2 * q * eta ∧
                d * (q * m - eta * b) = 2 * (N * (m + eta * S) + eta * (eta + kap)) := by
  sorry

theorem Letac.TripleCount.negativeCongruence :
    ∀ (l H Y D Delta b : ℤ),
      H = 4 * l + 3 →
        D = 4 * l ^ 2 + 5 * l →
          6 * (l * b - 3) = -2 * (l + 1) * (b - Delta) - l - 2 * (8 - H * b) - 3 * D - 8 * H →
            D * Y = (16 * l + 8) * b + 4 * Delta - 32 + l * (l - 2) → l ∣ 12 := by
  sorry

theorem Letac.TripleCount.positiveNorm :
    ∀ (L S M C : ℝ),
      64 ≤ L → 1 ≤ C → S ≤ 6 * C → 0 < M → M + L * C ≤ 3 * (S + 2) + 8 → False := by
  sorry

theorem Letac.TripleCount.negativeNorm :
    ∀ (L S m n M C T W K : ℝ),
      64 ≤ L →
        1 ≤ C →
          2 ≤ S →
            S ≤ 6 * C →
              W ≤ C + 1 →
                T = 1 ∨ T = 2 →
                  0 ≤ K →
                    1 ≤ n →
                      M ≤ -n * S + 1 →
                        m ≤ 2 * S + 2 + n / 2 → 3 * M = L * C - T * W + T * (T - 1) - T * m + K * n + 4 → False := by
  sorry

theorem Letac.TripleCount.zeroSlopePositive :
    ∀ (S N K M m W : ℝ),
      2 ≤ S → 1 ≤ N → 1 ≤ K → 0 ≤ W → N * S - 1 ≤ M → S - N / 2 ≤ m → 3 * M = -W - m - K * N + 4 → False := by
  sorry

theorem Letac.TripleCount.zeroSlopeNegative :
    ∀ (S n K M m W : ℝ),
      2 ≤ S → 1 ≤ n → 1 ≤ K → W ≤ 1 → M ≤ -n * S → m ≤ 2 * S + 2 + n / 2 → 3 * M = -W - m + K * n + 4 → False := by
  sorry

theorem Letac.TripleCount.affine :
    ∀ (L W m M N T d A H h b X J : ℤ),
      6 * h * M = 2 * (L - T) * h * W + T * (h * (L + 2 * (T - 1) + d) - 2 * m) - 8 * H - 2 * h * A * d →
        J = N * b - M →
          X = m + H * b →
            (6 * h * N - 2 * T * H) * b =
              2 * (L - T) * h * W + T * (h * (L + 2 * (T - 1)) - 2 * X) - (2 * A - T) * h * d - 8 * H + 6 * h * J := by
  sorry

theorem Letac.TripleCount.fourRoots :
    ∀ (W M N T S : ℝ),
      32 * S ≤ 100 * W →
        1 ≤ T →
          T ≤ 2 →
            1 ≤ N →
              S - 2 ≤ M →
                65000 ≤ S ∧ N ≤ 10 ∧ M ≤ 10 * S + 1 ∨ 4000000 ≤ S ∧ N ≤ 30 ∧ M ≤ 30 * S + 1 →
                  ∃ a b c d,
                    a < b ∧
                      b < 0 ∧
                        0 < c ∧
                          c < 1 ∧
                            1 < d ∧
                              Letac.TripleCount.poly W M N T a = 0 ∧
                                Letac.TripleCount.poly W M N T b = 0 ∧
                                  Letac.TripleCount.poly W M N T c = 0 ∧ Letac.TripleCount.poly W M N T d = 0 := by
  sorry

theorem Letac.TripleCount.positiveProjection :
    ∀ (L d r p W m eta T a V S : ℝ),
      L ≠ 0 →
        d ≠ 0 →
          a * S = 1 →
            2 * (m + eta * S) = a * (L + 2 * T - 2 * a + d * (1 - 2 * V)) →
              (L + 2) * (L + 2 * (T - 1) - d) = 2 * d * (r - p) + 4 * (W + m) →
                have x := 1 / L;
                have u := d / L;
                a * x * (r - p) =
                  a * ((1 + 2 * x) * (1 + 2 * (T - 1) * x) / u - (1 + 2 * x)) / 2 - 2 * x ^ 2 * (W * a - eta) / u -
                    a ^ 2 * x * ((1 + (2 * T - 2 * a) * x) / u + 1 - 2 * V) := by
  sorry

theorem Letac.TripleCount.cubicObstruction :
    ∀ (a : ℝ),
      0 < a →
        a ^ 4 - 2 * a ^ 3 - 3 * a ^ 2 + 9 * a - 2 = 0 →
          (∀ (p q r s : ℚ), ↑p + ↑q * a + ↑r * a ^ 2 + ↑s * a ^ 3 = 0 → p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0) → False := by
  sorry

theorem Letac.TripleCount.smallNorm :
    ∀ (W M S : ℝ), 4000000 ≤ S → 3 * W ≥ 4 * S - 15 → M ≥ -S - 2 → M ≤ -W - 2 → False := by
  sorry

theorem Letac.TripleCount.negativeTwo :
    ∀ (W M b S : ℝ),
      4000000 ≤ S →
        M ≤ -2 * S + 1 →
          M = -2 * b + 2 ∧ 5 * W = 8 * b - 15 ∧ M ≥ -10 - W ∨ M = -2 * b ∧ W = 2 * b - 1 ∧ W < 2 * S - 1 ∧ M < -2 * S →
            False := by
  sorry

theorem Letac.TripleCount.adjacentCounts :
    ∀ (q q₁ e K m : ℤ),
      2 ≤ q →
        -1 ≤ q₁ →
          e = 0 ∨ e = 1 →
            K = 2 ∧ m = 0 ∨ K = 3 ∧ 0 ≤ m ∧ m ≤ 2 →
              0 ≤ 1 + m * q + K * (q₁ - q) →
                q₁ ≠ (1 + e) * q → q₁ < 2 ∨ q < 3 ∧ q₁ < 3 → q₁ = 1 ∧ 2 ≤ q ∧ q ≤ 4 ∨ e = 1 ∧ q = 2 ∧ q₁ = 2 := by
  sorry

end