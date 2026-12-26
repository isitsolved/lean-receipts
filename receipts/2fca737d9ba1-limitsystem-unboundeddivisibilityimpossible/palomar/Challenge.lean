module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2fca737d9ba1; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Letac.LimitSystem.obstructionPoly
--   Letac.LimitSystem.divisor
--   Letac.LimitSystem.remR
--   Letac.LimitSystem.remPair
--   Letac.LimitSystem.sweep
--   Letac.LimitSystem.cert

theorem Letac.LimitSystem.unboundedDivisibilityImpossible :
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
                            ∀ (K : ℝ),
                              K ≠ 0 →
                                ¬∀ (B : ℝ),
                                    ∃ x,
                                      B < |x| ∧
                                        ∃ z,
                                          K * Letac.LimitSystem.obstructionPoly (↑h) (↑T) (↑G) (↑P) (↑Z) J x =
                                            ↑z * Letac.LimitSystem.divisor (↑G) (↑T) (↑P) (↑Z) x := by
  sorry

theorem Letac.LimitSystem.limitImpossible :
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
                            ¬∃ b,
                                ∀ (x : ℝ),
                                  Letac.LimitSystem.obstructionPoly (↑h) (↑T) (↑G) (↑P) (↑Z) J x =
                                    b * Letac.LimitSystem.divisor (↑G) (↑T) (↑P) (↑Z) x := by
  sorry

theorem Letac.LimitSystem.exactDivision :
    ∀ (h T G P Z J : ℝ),
      ∃ c,
        ∀ (x : ℝ),
          Letac.LimitSystem.obstructionPoly h T G P Z J x =
            (Letac.LimitSystem.remR h T G P Z J).1 + (Letac.LimitSystem.remR h T G P Z J).2 * x +
              c * Letac.LimitSystem.divisor G T P Z x := by
  sorry

theorem Letac.LimitSystem.remCasts :
    ∀ (h T G P Z J : ℤ),
      Letac.LimitSystem.remR ↑h ↑T ↑G ↑P ↑Z ↑J =
        (↑(Letac.LimitSystem.remPair h T G P Z J).1, ↑(Letac.LimitSystem.remPair h T G P Z J).2) := by
  sorry

theorem Letac.LimitSystem.remAffine :
    ∀ (h T G P Z J : ℝ),
      Letac.LimitSystem.remR h T G P Z J =
        ((Letac.LimitSystem.remR h T G P Z 0).1 +
            ((Letac.LimitSystem.remR h T G P Z 1).1 - (Letac.LimitSystem.remR h T G P Z 0).1) * J,
          (Letac.LimitSystem.remR h T G P Z 0).2 +
            ((Letac.LimitSystem.remR h T G P Z 1).2 - (Letac.LimitSystem.remR h T G P Z 0).2) * J) := by
  sorry

theorem Letac.LimitSystem.discreteRemainder :
    ∀ (G T P Z u v c : ℝ),
      (∀ (B : ℝ), ∃ x, B < |x| ∧ ∃ z, u + v * x = (↑z - c) * Letac.LimitSystem.divisor G T P Z x) → u = 0 ∧ v = 0 := by
  sorry

theorem Letac.LimitSystem.finiteSweep :
    (Letac.LimitSystem.sweep 1 1 && Letac.LimitSystem.sweep 2 1 &&
          Letac.LimitSystem.sweep 1 2 &&
        Letac.LimitSystem.sweep 2 2) =
      true := by
  sorry

theorem Letac.LimitSystem.finiteRange :
    ∀ (h T G P Z : ℤ),
      h = 1 ∨ h = 2 →
        T = 1 ∨ T = 2 →
          1 ≤ G →
            3 * G + 2 * T - 4 * h * T ≤ P →
              P ≤ 3 * G + 2 * T →
                T * P ≤ 6 * h * (2 - T) + 6 * (4 - T) - 2 * T * T →
                  4 * (2 * T - 7) ≤ 3 * Z - T * P + 4 * T * T →
                    3 * Z - T * P + 4 * T * T ≤ h * T → Letac.LimitSystem.cert h T G P Z = true := by
  sorry

theorem Letac.LimitSystem.affineObstruction :
    ∀ (a b c d J : ℝ),
      0 ≤ J → a + (c - a) * J = 0 → b + (d - b) * J = 0 → a * d ≠ b * c ∨ (c - a) * a > 0 ∨ (d - b) * b > 0 → False := by
  sorry

theorem Letac.LimitSystem.normOffset :
    ∀ (L q h η d N x P G Z T : ℤ),
      2 * h * N = L * η + h * q * d →
        x = η - h * q →
          P = 4 * (L + h * q) + x → G = L + d - x → Z = 4 * h * N - T * x → x ^ 2 + (2 * T - P) * x + 2 * Z = 4 * h * q * G := by
  sorry

theorem Letac.LimitSystem.nextOrder :
    ∀ (x P G Z T q h d H R Y : ℝ),
      x ^ 2 + (2 * T - P) * x + 2 * Z = 4 * h * q * G →
        4 * d = 4 * h * q + 5 * x + 4 * G - P →
          H = h * q + x →
            (d - H) ^ 2 - G * d / 4 + T * (d - H) + R + Y = 0 →
              (3 * G - P + 2 * T) * x + (4 * G - P) ^ 2 - 2 * Z - G * (4 * G - P) + 4 * T * (4 * G - P) + 16 * R + 16 * Y =
                0 := by
  sorry

theorem Letac.LimitSystem.congruence :
    ∀ (h T x q G P Z D X J b m M : ℤ),
      x ^ 2 + (2 * T - P) * x + 2 * Z = 4 * h * q * G →
        D = P - 3 * G - 4 * T →
          2 * h * X = 4 * h * q + 3 * x + D →
            8 * h * J = 2 * q * (P - D) + (P - x) * X - 2 * (P - x) * q →
              X = q * m + (h * q + x) * b →
                (Z + T * x) * b = 4 * h * (q * M + J) →
                  4 * h * Z * b = 6 * Z + D * (P - 2 * T - x) + 4 * h * q * (4 * h * M + T * (m + h * b) + 2 * T) := by
  sorry

theorem Letac.LimitSystem.recoverM :
    ∀ (x P G Z T q h D C b m M : ℝ),
      q ≠ 0 →
        h ≠ 0 →
          x ^ 2 + (2 * T - P) * x + 2 * Z = 4 * h * q * G →
            D = P - 3 * G - 4 * T →
              4 * h * Z * C = D →
                b = 2 * h * C * (P - 2 * T - x) + 3 →
                  2 * h * h * q * m + (h * q + x) * b = 4 * h * q + 3 * x + D →
                    16 * h * h * q * M + 4 * h * q * (P - D) + (P - x) * (3 * x + D) = 2 * (Z + T * x) * b →
                      2 * h * m = 1 + 2 * h * C * (x - P + 2 * T + 4 * G) ∧ h * M = -T - h * T * G * C := by
  sorry

theorem Letac.LimitSystem.scalarOffset :
    ∀ (L H d T A W W₀ h m m₀ M M₀ c R P Z x N η : ℝ),
      4 * h * N = Z + T * x →
        h * η = H →
          4 * (L + H) = P + 3 * x →
            h * W = T * R + h * W₀ →
              m = -η * R + m₀ →
                M = N * R + M₀ →
                  3 * M = (L - T) * W + T * (c - m) - 4 * η - A * d →
                    (3 * Z - T * P + 4 * T ^ 2) * R = 4 * h * ((L - T) * W₀ + T * (c - m₀) - 4 * η - A * d - 3 * M₀) := by
  sorry

theorem Letac.LimitSystem.bounds :
    ∀ (h T A g K G P Z Q V F p : ℝ),
      0 < h →
        0 < T →
          g ≤ 0 →
            0 ≤ Q →
              h * Q ≤ 1 →
                0 ≤ V →
                  V ≤ 1 →
                    0 ≤ F →
                      4 * F ≤ 1 →
                        0 ≤ p →
                          p ≤ 1 →
                            A ≤ 2 →
                              T ≤ 2 →
                                K = 2 * A - T →
                                  P = 3 * G + 2 * T - 4 * h ^ 2 * T * Q * V →
                                    3 * Z = T * P + 4 * h * T * F + 4 * h * g * Q - 4 * T ^ 2 →
                                      Z + T * P = -4 * h * T * F + 8 * h * (A - T) * p + 8 * K + 4 * h * g * Q - 4 * T ^ 2 →
                                        3 * G + 2 * T - 4 * h * T ≤ P ∧
                                          P ≤ 3 * G + 2 * T ∧
                                            4 * g ≤ 3 * Z - T * P + 4 * T ^ 2 ∧
                                              3 * Z - T * P + 4 * T ^ 2 ≤ h * T ∧
                                                T * P ≤ 6 * h * (2 - T) + 6 * (4 - T) - 2 * T ^ 2 := by
  sorry

theorem Letac.LimitSystem.coefficientLimit :
    ∀ (h T g Q F Z P J A B e : ℝ),
      0 < h →
        0 < Q →
          h = 2 - e →
            g = 2 * T + B - 2 * A - 4 →
              Q * J = (2 * T + B - e * A) * Q + T * F →
                3 * Z = T * P + 4 * h * T * F + 4 * h * g * Q - 4 * T ^ 2 → 3 * Z - T * P + 4 * T * T = 0 → J = 4 + h * A := by
  sorry

end