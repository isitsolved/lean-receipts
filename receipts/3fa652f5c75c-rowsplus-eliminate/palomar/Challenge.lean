module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3fa652f5c75c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Letac.Last.eliminate :
    ∀ (T L U d c X y w a0 A H : ℝ),
      A = U + L →
        2 * c = 2 * T - 3 + a0 + d →
          H = L - X →
            3 * d * w = (2 * T - 3 - 3 * a0) * X + 2 * y + 4 * L * c + 2 * d * U - 2 * (3 * T - 5) * L - 3 * d →
              3 * d * w = (1 - a0) * X + 2 * y + (4 + 2 * a0 - 2 * T) * H + d * (2 * A - 3) := by
  sorry

theorem Letac.Last.big :
    ∀ (a u : ℝ),
      0 < 1 - a * (1 - a) - u → 1 / 2 ≤ a → 1 - (1 + a) * (a * (1 - a)) ≤ a * (2 - 3 * a * (1 - a)) + (1 - 2 * a) * u := by
  sorry

theorem Letac.Last.boundLarge :
    ∀ (a j : ℝ), 0 < a → a < 1 → j * (1 - a) ≤ (1 + a) * (a * (1 - a)) → j < 2 := by
  sorry

theorem Letac.Last.withSecondary :
    ∀ (a u i : ℝ),
      0 < a →
        0 < 1 - a * (1 - a) - u → a * (2 - 3 * a * (1 - a)) + (1 - 2 * a) * u + (1 - a * (1 - a) - u) + i * a ≤ 1 → i < 2 := by
  sorry

theorem Letac.Last.smallRoot :
    ∀ a < 1 / 2, 6 * (a * (1 - a)) < 1 → a < 1 / 4 := by
  sorry

theorem Letac.Last.sharedEndpoint :
    ∀ (j s z J S Z N a0 : ℤ),
      j + s + z = 1 →
        4 * N = -(1 - a0) * (J + S + Z - j - s - z) →
          N ≠ 0 → -1 ≤ a0 → a0 ≤ 1 → 0 ≤ J ∧ J ≤ 1 → 0 ≤ Z ∧ Z ≤ 1 → 0 ≤ S → 1 ≤ S := by
  sorry

theorem Letac.Last.largeSlope :
    ∀ (d T U p : ℝ),
      1 < d →
        1 ≤ T →
          T ≤ 2 →
            U = 0 ∨ U = -1 →
              p = 0 ∨ p = 1 →
                have theta := (2 * T - 3 + U + d) / 2 * (1 - U) / 2 - d * p / 2;
                -(d + 1) / 2 ≤ theta ∧ theta ≤ (d + 1) / 2 := by
  sorry

theorem Letac.Last.largeContradiction :
    ∀ (d i X K theta A u0 : ℝ),
      1 < d →
        1 ≤ i →
          X ≤ 0 →
            u0 ≤ 0 →
              A ≤ 2 →
                -(d + 1) / 2 ≤ theta →
                  theta ≤ (d + 1) / 2 → -2 ≤ K → K ≤ 2 → 3 * d * i = (1 - u0) * X + K * theta + d * (2 * A - 3) → False := by
  sorry

theorem Letac.Last.finiteSecondary :
    ∀ (T u0 d s z R S Z p q : ℤ),
      1 ≤ T →
        -1 ≤ u0 ∧ u0 ≤ 1 →
          0 ≤ s ∧ 0 ≤ z ∧ s + z ≤ 1 →
            0 ≤ R ∧ 0 ≤ S →
              0 ≤ Z →
                0 ≤ p →
                  q ≤ 5 →
                    2 * d = u0 - S + R → q = p + 2 * T - 3 + u0 + d - s - 2 * z + S + 2 * Z → R + S ≤ 19 ∧ -10 ≤ d ∧ d ≤ 10 := by
  sorry

theorem Letac.Last.countGap :
    ∀ (q q1 t t1 X : ℤ),
      0 ≤ q →
        0 ≤ q1 →
          q1 ≤ q + 3 →
            0 ≤ t ∧ t ≤ 1 → 0 ≤ t1 ∧ t1 ≤ 1 → X = q1 - t1 - q + t + 1 ∨ X = t1 - q1 - t + q + 1 → -(q + 5) ≤ X ∧ X ≤ q + 5 := by
  sorry

theorem Letac.Rows.shift :
    ∀ (e I T A B L U : ℤ),
      e = 0 ∧ I = 1 ∨ e = 1 ∧ I = 0 →
        1 ≤ T ∧ T ≤ 2 → 1 ≤ B ∧ B ≤ 2 → A = U + L → B = I * T + e * U + 2 * L → e = 0 ∧ L = 0 ∧ B = T ∨ e = 1 ∧ L = B - A := by
  sorry

theorem Letac.Rows.project :
    ∀ (a u e I : ℝ),
      have b := 1 - a;
      have g := a * b;
      have D := a * (1 - g - u) + b * u;
      have D' := D + e * b * u + a * (1 - 2 * g - I * a - e * u);
      (1 + e) * D - D' + (1 - e - I) * a + I * g = (2 - e) * a * g ∧ a + u - a * g - D = 2 * a * u := by
  sorry

theorem Letac.Rows.determinant :
    ∀ (t x y c d r s g v : ℝ),
      (t - v) * ((t - 1) * (t * (t - c) - y) + t * x) + d * ((t - 1) * (-t * g - s) + t * r) =
        t ^ 4 - (1 + c + v) * t ^ 3 + (c * v + c + v - d * g + x - y) * t ^ 2 -
              (c * v - d * g + v * (x - y) - d * (r - s) - y) * t +
            d * s -
          v * y := by
  sorry

theorem Letac.Rows.coefficients :
    ∀ (c v d g x y r s L : ℝ),
      L = c * v - d * g + x - y →
        c * v - d * g + v * (x - y) - d * (r - s) - y = L + (v - 1) * (x - y) - d * (r - s) - y ∧
          L - (c * v - d * g + v * (x - y) - d * (r - s) - y) + (d * s - v * y) = (1 - v) * x + d * r := by
  sorry

theorem Letac.Rows.endpoint :
    ∀ (x y d i j s z I a0 : ℝ),
      have v := (1 - a0 - d) / 2;
      have r := (1 - x - (1 - i - s - z + I * z)) / 2;
      have t := (-y - (1 - j - s - z)) / 2;
      2 * (d * t - v * y) = d * (j + s + z - 1) - (1 - a0) * y ∧
        2 * ((1 - v) * x + d * r) = (1 + a0) * x + d * (i + s + z - I * z) := by
  sorry

theorem Letac.Rows.difference :
    ∀ (L d c a0 p s z : ℝ),
      L - c * ((1 - a0 - d) / 2) + d * ((p - s - 2 * z - c) / 2) = L - c * (1 - a0) / 2 + d * (p - s - 2 * z) / 2 := by
  sorry

end