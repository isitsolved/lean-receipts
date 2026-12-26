module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 4bb6753f1fd7; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Letac.LinearBound.traceDifference :
    ∀ (A T B W M I L m d c e k h H η r i p z j r₁ i₁ p₁ z₁ j₁ V : ℝ),
      k = 1 + e →
        h = 2 - e →
          h * W = I * T + e * A - B →
            z₁ + j₁ - k * (z + j) = H - e →
              H = h * η →
                i₁ + p₁ - k * (i + p) = (I + 2) * (z₁ - k * z) + j₁ - k * j + h * m - 1 →
                  r₁ - k * r = p₁ - k * p - h * (z₁ - k * z) + e + h * (d - c) + I →
                    3 * M = (L - T) * W + T * (c - m) - 4 * η - A * d →
                      2 * c = L + d + 2 * (T - 1) →
                        have J := T * i + (A + W) * (r + 1) - W * (p - 1) + V + (T - 1) * W + M;
                        have J₁ := T * i₁ + (A + W) * (r₁ + k) - W * (p₁ + I - 1) + k * V + 3 * ((T - 1) * W + M);
                        J₁ - k * J =
                          (A - T) * (p₁ - k * p - h * c) + (B + T - 2 * A) * (z₁ - k * z) + (T - 4) * H - T * k +
                                A * (e + I) +
                              h * (-2 * M + W * (L + d) / 2) -
                            h * W * T := by
  sorry

theorem Letac.LinearBound.firstTrace :
    ∀ (M T A B W i j r s z J e : ℝ),
      M =
          T * i + (2 * A - T) * r + (A - T) * (s + e * z - r) + A + 4 - T - (4 - T) * j - 2 * J +
              (B - 4 - e * (A - T)) * z -
            (T - 1 + s + e * z - r + (2 - e) * z) * W →
        M = T * i + (A + W) * r - (W + T - A) * s - (4 + 2 * W - B) * z + A + 4 - T - (4 - T) * j - 2 * J - (T - 1) * W := by
  sorry

theorem Letac.LinearBound.secondProjection :
    ∀ (d L r p h z W m T : ℝ),
      2 * d * (1 - (p - r - L - 1 - h * z)) = (L + 2) * (L + d + 2 * (T - 1)) - 4 * (W + m) →
        d * (2 * (r - p + h * z) + L + 2) = (L + 2) * (L + 2 * (T - 1)) - 4 * (W + m) := by
  sorry

theorem Letac.LinearBound.largeRatio :
    ∀ (h l t v : ℝ),
      0 < h → 4 * l = -h * (3 + t) → v = -l * t → 5 * l + 4 * h + v = 0 → t = 1 ∧ l = -h ∧ v = h := by
  sorry

theorem Letac.LinearBound.secondPositive :
    ∀ (h e k l t v : ℝ),
      e = 0 ∨ e = 1 →
        h = 2 - e → k = 1 + e → 4 * l = -h * (3 + t) → v = -l * t → 0 < k * (e - l) - h ^ 2 * t + h * (v - l) / 2 := by
  sorry

theorem Letac.LinearBound.impossibleFirst :
    ∀ (h r : ℝ), 0 < h → 2 ≤ r → h * (2 * (r + h) - h) = (-h) ^ 2 → False := by
  sorry

theorem Letac.LinearBound.boundedSmallS :
    ∀ (D R G l t M : ℝ),
      0 < D →
        0 < R →
          0 < G → G < 9 * R → l ≤ 1 → M = -D * l - R → 3 * M = D * l + G * t → l * (t - 1) = 4 * t → 0 < t ∧ t < 1 ∧ l < 0 := by
  sorry

theorem Letac.LinearBound.positiveSmallS :
    ∀ (l t e h : ℝ),
      e = 0 ∨ e = 1 → h = 2 - e → 0 < t → l < 0 → l * (t - 1) = 4 * t → 0 < 3 * (e - l) - (h + 2) * h * t - h * e := by
  sorry

theorem Letac.LinearBound.smallSContradiction :
    ∀ (D R G P l t M : ℝ),
      0 < D →
        0 < P →
          G + 2 * P = R + 4 * D →
            0 < t → M = -D * l - R → 3 * M = D * l + G * t → l * (t - 1) = 4 * t → 2 * M = -P * t → False := by
  sorry

theorem Letac.LinearBound.boundedSmallR :
    ∀ (C R G l t h : ℝ),
      0 ≤ C → 0 < R → G < 3 * R → 0 < h → 0 ≤ l → -4 * C * l = 3 * R + G * t → l * (1 + t) = -2 * h * t → False := by
  sorry

theorem Letac.LinearBound.exceptional :
    ∀ (B l t : ℝ),
      B = 1 ∨ B = 2 →
        0 ≤ l → -1 ≤ 3 * t → 4 * l = 3 * (4 - B) + (B - 8) * t → l * (1 + t) = -4 * t → B = 2 ∧ l = 2 ∧ 3 * t = -1 := by
  sorry

theorem Letac.LinearBound.exceptionalFactor :
    ∀ (L q eta E : ℝ),
      4 * L = 6 * q - 6 * eta + E → 4 * (L * (eta + q) + 4 * eta * q) = (q + 3 * eta) * (6 * q - 2 * eta) + E * (eta + q) := by
  sorry

theorem Letac.LinearBound.largeSecond :
    ∀ (q l t v : ℝ), 0 ≤ q → 0 < t → 0 < l → -l * t + q * v = 0 → q = 0 → False := by
  sorry

theorem Letac.LinearBound.fixedReduction :
    ∀ (A W M T I L eta Z c d m : ℝ),
      3 * M = (L - T) * W + T * (c - m) - 4 * eta - A * d →
        m = -(I + 2) * eta →
          c = -2 * eta → d = -4 * eta - L → Z = M + T * W / 3 → 3 * Z = (A + W) * L + (T * I - 4 + 4 * A) * eta := by
  sorry

theorem Letac.LinearBound.fixedOther :
    ∀ (A W M T I L eta Z h c d m : ℝ),
      3 * M = (L - T) * W + T * (c - m) - 4 * eta - A * d →
        m = -(I + 2) * eta →
          c = L + h * eta →
            d = L + 2 * h * eta → Z = M + T * W / 3 → 3 * Z = (W + T - A) * L + (T * (I + 2 + h) - 4 - 2 * h * A) * eta := by
  sorry

theorem Letac.LinearBound.traceLimit :
    ∀ (A T B W P t l : ℝ),
      P = 4 + 2 * W - B → l * (t - 1) = 4 * t → (W + T - A) * l * (1 - t) / 2 + (B + 2 * T - 2 * A - 4) * t = -P * t := by
  sorry

end