module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt bf99c2f26bc9; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem HigherFKG.shared_switch :
    ∀ {R : Type u_1} [inst : CommRing R] [inst_1 : PartialOrder R] [IsOrderedRing R] (D : R → R),
      (∀ (x y : R), D (x * y) = D x * y + x * D y) →
        ∀ (φ H A B C V W p q : R),
          D φ = φ * (1 - H) →
            D H = W - H →
              D C = V - C →
                0 ≤ φ * (V - A * B) →
                  0 ≤ D (φ * H) →
                    0 ≤ D (φ * C) →
                      0 ≤ φ * H →
                        0 ≤ H - A - B + C →
                          0 ≤ p → 0 ≤ q → 0 ≤ φ * ((p + q) * (q * V + p * W) - (q * A + p * H) * (q * B + p * H)) := by
  sorry

theorem KahnBound.curvature :
    ∀ (x y X Y h l δ R E M I J H : ℝ),
      0 ≤ x →
        0 ≤ y →
          x ≤ X →
            y ≤ Y →
              0 ≤ h →
                0 ≤ l →
                  0 ≤ δ →
                    0 ≤ R →
                      0 ≤ E →
                        R ^ 2 ≤ δ * E →
                          M ≤ l + I * y + δ * X + R →
                            M ≤ h + J * x →
                              (I + J) * y ≤ 2 * (h + l + R) →
                                (I + J) * x ≤ 2 * (h + l + R + δ * X) →
                                  2 * (x * l + y * h) + (E + δ * (X ^ 2 + Y ^ 2)) / 12 ≤ H →
                                    6 * (h * y + M * (x + y)) ≤ 288 * H := by
  sorry

theorem CubeCertificate.covariance :
    ∀ {R : Type u_1} [inst : CommRing R] (x0 x1 x2 x3 x4 x5 x6 x7 : R),
      6 *
          (100 * (15 * x0 ^ 2 + 11 * (x1 ^ 2 + x2 ^ 2 + x4 ^ 2) + 13 * (x3 ^ 2 + x5 ^ 2 + x6 ^ 2 + x7 ^ 2)) -
            (15 * x0 + 11 * (x1 + x2 + x4) + 13 * (x3 + x5 + x6 + x7)) ^ 2) =
        312 * ((x7 - x3) ^ 2 + (x7 - x3) ^ 2 + (x7 - x6) ^ 2 + (x7 - x5) ^ 2 + (x7 - x6) ^ 2 + (x7 - x5) ^ 2) +
                      75 *
                        ((x1 - x0 + x2 - x0) ^ 2 + (x2 - x0 + x1 - x0) ^ 2 + (x4 - x0 + x2 - x0) ^ 2 +
                              (x1 - x0 + x4 - x0) ^ 2 +
                            (x2 - x0 + x4 - x0) ^ 2 +
                          (x4 - x0 + x1 - x0) ^ 2) +
                    69 *
                      ((x1 - x0 + x3 - x1) ^ 2 + (x2 - x0 + x3 - x2) ^ 2 + (x4 - x0 + x6 - x4) ^ 2 +
                            (x1 - x0 + x5 - x1) ^ 2 +
                          (x2 - x0 + x6 - x2) ^ 2 +
                        (x4 - x0 + x5 - x4) ^ 2) +
                  711 *
                    ((x1 - x0 + x3 - x2) ^ 2 + (x2 - x0 + x3 - x1) ^ 2 + (x4 - x0 + x6 - x2) ^ 2 + (x1 - x0 + x5 - x4) ^ 2 +
                        (x2 - x0 + x6 - x4) ^ 2 +
                      (x4 - x0 + x5 - x1) ^ 2) +
                195 *
                  ((x1 - x0 + x7 - x6) ^ 2 + (x2 - x0 + x7 - x5) ^ 2 + (x4 - x0 + x7 - x3) ^ 2 + (x1 - x0 + x7 - x6) ^ 2 +
                      (x2 - x0 + x7 - x5) ^ 2 +
                    (x4 - x0 + x7 - x3) ^ 2) +
              156 *
                ((x3 - x1 + x3 - x2) ^ 2 + (x3 - x2 + x3 - x1) ^ 2 + (x6 - x4 + x6 - x2) ^ 2 + (x5 - x1 + x5 - x4) ^ 2 +
                    (x6 - x2 + x6 - x4) ^ 2 +
                  (x5 - x4 + x5 - x1) ^ 2) +
            117 *
              ((x3 - x1 + x6 - x4) ^ 2 + (x3 - x2 + x5 - x4) ^ 2 + (x6 - x4 + x3 - x1) ^ 2 + (x5 - x1 + x6 - x2) ^ 2 +
                  (x6 - x2 + x5 - x1) ^ 2 +
                (x5 - x4 + x3 - x2) ^ 2) +
          624 *
            ((x3 - x1 + x7 - x5) ^ 2 + (x3 - x2 + x7 - x6) ^ 2 + (x6 - x4 + x7 - x5) ^ 2 + (x5 - x1 + x7 - x3) ^ 2 +
                (x6 - x2 + x7 - x3) ^ 2 +
              (x5 - x4 + x7 - x6) ^ 2) := by
  sorry

end