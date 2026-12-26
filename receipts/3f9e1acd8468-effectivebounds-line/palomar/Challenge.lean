module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3f9e1acd8468; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Letac.EffectiveBounds.line :
    ∀ (T W A L d b m₂ η₂ M : ℤ),
      6 * M = 2 * (L - T) * W + T * (L + d + 2 * (T - 1) - m₂) - 4 * η₂ - 2 * A * d →
        4 * M = 2 * d * b - L * m₂ - 2 * η₂ →
          (6 * b + 2 * (2 * A - T)) * d = (3 * m₂ + 4 * W + 2 * T) * L + T * (4 * (T - 1 - W) - 2 * m₂) - 2 * η₂ := by
  sorry

theorem Letac.EffectiveBounds.divisorSieve :
    ∀ (α β γ L d T l y : ℤ),
      β * d = α * L + γ →
        2 * d * (1 - y) = (L + 2) * (L + d + 2 * (T - 1)) + l - 4 * (T - 1) → d ∣ γ ^ 2 - 2 * T * α * γ + l * α ^ 2 := by
  sorry

theorem Letac.EffectiveBounds.shortLine :
    ∀ (α β γ L d B : ℤ),
      β * d = α * L + γ → |L + d| ≤ B ∨ |L - d| ≤ B → 0 ≤ β → |β - |α|| * |d| ≤ |γ| + |α| * B := by
  sorry

theorem Letac.EffectiveBounds.remainderCollapse :
    ∀ (a b x d z : ℤ),
      |a| ≤ 10 ^ 310 → |b| ≤ 10 ^ 310 → 10 ^ 400 ≤ |x| → x ^ 2 ≤ 1000 * d → a + b * x = z * d → a = 0 ∧ b = 0 := by
  sorry

theorem Letac.EffectiveBounds.effectiveObstruction :
    ∀ (h T G P Z : ℤ) (J : ℝ),
      h = 1 ∨ h = 2 →
        T = 1 ∨ T = 2 →
          1 ≤ G →
            3 * G + 2 * T - 4 * h * T ≤ P →
              P ≤ 3 * G + 2 * T →
                T * P ≤ 6 * h * (2 - T) + 6 * (4 - T) - 2 * T * T →
                  4 * (2 * T - 7) ≤ 3 * Z - T * P + 4 * T * T →
                    3 * Z - T * P + 4 * T * T ≤ h * T →
                      Z ≠ 0 →
                        0 ≤ J →
                          (3 * Z - T * P + 4 * T * T = 0 → J = 4 + ↑h ∨ J = 4 + 2 * ↑h) →
                            ∀ (a b x d z : ℤ) (scale : ℝ),
                              scale ≠ 0 →
                                |a| ≤ 10 ^ 310 →
                                  |b| ≤ 10 ^ 310 →
                                    10 ^ 400 ≤ |x| →
                                      x ^ 2 ≤ 1000 * d →
                                        a + b * x = z * d →
                                          ↑a = scale * (Letac.LimitSystem.remR (↑h) (↑T) (↑G) (↑P) (↑Z) J).1 →
                                            ↑b = scale * (Letac.LimitSystem.remR (↑h) (↑T) (↑G) (↑P) (↑Z) J).2 → False := by
  sorry

theorem Letac.EffectiveBounds.quadraticGap :
    ∀ (x P G Z T q h : ℝ),
      x ^ 2 + (2 * T - P) * x + 2 * Z = 4 * h * q * G →
        1 ≤ h →
          0 < q → 0 < x ^ 2 → |(2 * T - P) * x + 2 * Z| ≤ x ^ 2 / 2 → 0 < G ∧ x ^ 2 ≤ 8 * h * q * G ∧ 2 * h * q * G ≤ x ^ 2 := by
  sorry

theorem Letac.EffectiveBounds.shiftExact :
    ∀ (X h q x D : ℤ),
      |2 * h * X - (4 * h * q + 3 * x + D)| < 1 → 2 * h * X = 4 * h * q + 3 * x + D := by
  sorry

theorem Letac.EffectiveBounds.finalRound :
    ∀ (a b : ℤ), ↑a < ↑b + 1 → a ≤ b := by
  sorry

theorem Letac.EffectiveBounds.firstBranchIdentity :
    ∀ (l t D R G P m : ℝ),
      G + 2 * P = R + 4 * D → R - (R + 4 * D) * t = m + D * l + R + (3 * m - D * l - G * t) - 2 * (2 * m + P * t) := by
  sorry

theorem Letac.EffectiveBounds.normCancel :
    ∀ (l t D R m : ℝ),
      m * (1 - t) = (m + D * l + R) * (1 - t) - D * (l * (1 - t) + 4 * t) - (R - (R + 4 * D) * t) := by
  sorry

theorem Letac.EffectiveBounds.activeSign :
    ∀ (l t h : ℝ), 3 * l + 4 * h * t = l * (3 + h * (t - 1)) - h * (l * (t - 1) - 4 * t) := by
  sorry

theorem Letac.EffectiveBounds.exceptional :
    ∀ (L q η : ℝ),
      4 * (L * (η + q) + 4 * q * η) = (q + 3 * η) * (6 * q - 2 * η) + (4 * L - 6 * q + 6 * η) * (η + q) := by
  sorry

theorem Letac.EffectiveBounds.rowGrowth :
    ∀ (L d r p z h W m T : ℝ),
      d * (2 * (r - p + h * z) + L + 2) = (L + 2) * (L + 2 * (T - 1)) - 4 * (W + m) →
        2 * d * r = L * (L + d) - 2 * d * (L + h * z) + 2 * T * L + 4 * (T - 1) - 4 * (W + m) + 2 * d * (p - 1) := by
  sorry

theorem Letac.EffectiveBounds.massTrace :
    ∀ (h T g Q F Z P p A K u v : ℝ),
      3 * Z = T * P + 4 * h * T * F + 4 * h * g * Q - 4 * T ^ 2 + u →
        Z + T * P = -4 * h * T * F + 8 * h * (A - T) * p + 8 * K + 4 * h * g * Q - 4 * T ^ 2 + v →
          4 * T * P = 4 * (-4 * h * T * F + 6 * h * (A - T) * p + 6 * K + 2 * h * g * Q - 2 * T ^ 2) + 3 * v - u := by
  sorry

theorem Letac.EffectiveBounds.separatedInteger :
    ∀ (x y : ℤ), |y| < |x| → x ∣ y → y = 0 := by
  sorry

theorem Letac.EffectiveBounds.countCollapse :
    ∀ (B n q q₁ x : ℝ),
      n = q + q₁ → x = q₁ - 3 * q → B ≤ n → 0 ≤ B → |x| ≤ n / 200 → 24 * n / 100 ≤ q ∧ q ≤ 26 * n / 100 ∧ B ≤ 5 * q := by
  sorry

end