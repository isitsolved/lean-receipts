module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ded5f333d85c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Letac.AffineRows.shift :
    ∀ (a u I H e : ℝ),
      have b := 1 - a;
      have g := a * b;
      have v := 1 - g - u;
      have w := 1 - 2 * g - I * a - H * b - e * u;
      have D := a * v + b * u;
      (1 + e) * D - (D + e * b * u + a * w) + (1 - e) * a - I * a + (I - H) * g = (2 - e) * a * g ∧
        D + a * (w + e * u) = 1 - (1 + a + H) * g + (2 * a - 1) * v - I * a ^ 2 := by
  sorry

theorem Letac.AffineRows.singles :
    ∀ (i j r s z p I H e : ℤ),
      0 ≤ i →
        0 ≤ j →
          0 ≤ s →
            0 ≤ z →
              i + s + z - I * z = 1 →
                j + s + z - H * z = 1 →
                  r = s + e * z →
                    p = s + 2 * z →
                      I = 0 ∨ H = 0 →
                        i = 1 ∧ j = 1 ∧ r = 0 ∧ s = 0 ∧ z = 0 ∧ p = 0 ∨
                          i = 0 ∧ j = 0 ∧ r = 1 ∧ s = 1 ∧ z = 0 ∧ p = 1 ∨ i = I ∧ j = H ∧ r = e ∧ s = 0 ∧ z = 1 ∧ p = 2 := by
  sorry

theorem Letac.AffineRows.third :
    ∀ (T U l M i j r s z p e I H D B L : ℤ),
      D =
          4 - T * i - (4 - T) * j - U * r - (4 - 2 * l - U) * s - (4 - 4 * l - e * U - T * I - (4 - T) * H) * z -
            2 * l * p →
        2 * B = T + U - ((3 * T - 2) * l - 3 * M) - D →
          L = T * i + U * (r + 1) + l * (p + 1 - T) + M - B →
            2 * L =
              T * i - (4 - T) * j + U * (r + 1) + 4 - T + T * l + (2 * l + U - 4) * s +
                  (4 * l + e * U + T * I + (4 - T) * H - 4) * z -
                M := by
  sorry

theorem Letac.AffineRows.digits :
    ∀ (T L a b j q : ℤ),
      T = 1 ∨ T = 2 →
        0 ≤ a →
          0 ≤ b →
            a + b ≤ 1 →
              j = 0 ∨ j = 1 →
                q = 0 ∨ a + b = 0 ∧ 1 ≤ T + q ∧ T + q ≤ 2 →
                  L = T + q + (4 - T) * a - T * b + (3 - 2 * T) * (1 - j) → -1 ≤ L ∧ L ≤ 5 := by
  sorry

theorem Letac.AffineRows.recover :
    ∀ (t d T C k h S z Z m R e : ℤ),
      C = 2 * T - 3 + t + d →
        2 * m = h * C + 4 * (Z - k * z) →
          h * d = k * t + R - S - e * Z →
            t = C - (2 * T - 3) - d ∧ 4 * Z = 4 * (k * z) + 2 * m - h * C ∧ R = S + e * Z - k * t + h * d := by
  sorry

theorem Letac.AffineRows.eliminateZ :
    ∀ (C T t d z f V q P : ℤ),
      t = C - (2 * T - 3) - d →
        f + V * C - 2 * q * V * d = (1 - t) * C + 2 * d * (2 * z - P + q * t) →
          d * (4 * z + C - 2 * P + 2 * q * (t + V)) = C ^ 2 + (V + 2 - 2 * T) * C + f := by
  sorry

theorem Letac.AffineRows.line :
    ∀ (C T t d z f V q P I x l A i j : ℤ),
      d * (4 * z + C - 2 * P + 2 * q * (t + V)) = C ^ 2 + (V + 2 - 2 * T) * C + f →
        t = C - (2 * T - 3) - d →
          12 * d * (i - j + V * z) + 4 * (1 + t) * l - 2 * (x - (1 - I) * C - 2 * q * (1 + I) * d) -
                  (5 + 3 * t - 2 * T) * (f + V * C - 2 * q * V * d) -
                4 * d * (2 * A - 3) =
              0 →
            have k := 5 - 3 * (2 * T - 3) - 2 * T;
            (3 * V * (V + 2 - 2 * T) + 4 * l + 2 * (1 - I) - k * V - 3 * f) * C +
                        (12 * (i - j) + 6 * V * P - 4 * l + 3 * f - 4 * (2 * A - 3) +
                            q * (-6 * V ^ 2 + 4 * (1 + I) + 2 * V * (5 - 2 * T))) *
                          d +
                      3 * V * f +
                    4 * (1 - (2 * T - 3)) * l -
                  2 * x -
                k * f =
              0 := by
  sorry

theorem Letac.AffineRows.freeTrace :
    ∀ (t d z C T H q x y s l i j A L M : ℤ),
      12 * M =
          4 * (1 - t) * l + T * (4 * l - x + y + H * C - 2 * q * H * d) - 4 * (y - (1 - H) * C - 2 * q * (1 + H) * d) -
            4 * d * A →
        2 * L =
            T * i - (4 - T) * j + (A - l) * (s + q * t - t + 1) + 4 - T + T * l + (l + A - 4) * (s + q * t) +
                (4 * l + (4 - T) * H - 4) * z -
              M →
          24 * L =
            (16 * t + 8 * T - 16) * l + 48 * l * z +
              (12 *
                      (T * i - (4 - T) * j + A * (s + q * t - t + 1) + 4 - T + (A - 4) * (s + q * t) +
                        ((4 - T) * H - 4) * z) -
                    T * (-x + y + H * C - 2 * q * H * d) +
                  4 * (y - (1 - H) * C - 2 * q * (1 + H) * d) +
                4 * d * A) := by
  sorry

theorem Letac.AffineRows.clearDen :
    ∀ (a B c J m l d t u v z : ℤ),
      J * l = a * t + B * d + c →
        m = a * t + c → 4 * d * z = d * u + v + 4 * l → 4 * d * z * J = d * (u * J + 4 * B) + v * J + 4 * m := by
  sorry

theorem Letac.AffineRows.signBound :
    ∀ (D t v g f z : ℝ),
      D ≠ 0 →
        0 ≤ z →
          -t + v < 0 →
            0 < t ^ 2 + g * t + f →
              4 * D * z = D * (-t + v) + t ^ 2 + g * t + f → 0 < D ∧ (t ^ 2 + g * t + f ≤ 2 * t * (t - v) → D ≤ 2 * t) := by
  sorry

theorem Letac.AffineRows.lambdaBound :
    ∀ (l J n t a c b : ℝ),
      0 < n → n ≤ t → 0 ≤ l → 4 * t ≤ J → 0 ≤ c → J * l ≤ a * t + c + b * t → 4 * n * l ≤ a * n + c + b * n := by
  sorry

theorem Letac.AffineRows.resultant :
    ∀ (d C a b c g f m : ℤ),
      a * C + b * d + c = 0 → d * m = C ^ 2 + g * C + f → d ∣ c ^ 2 - a * c * g + f * a ^ 2 := by
  sorry

theorem Letac.AffineRows.quadraticIdentity :
    ∀ (d z t T H q P x y l : ℤ),
      d * (4 * z + (t + 2 * T - 3 + d) - 2 * P + 2 * q * (t + H)) =
          (t + 2 * T - 3 + d) ^ 2 + (H + 2 - 2 * T) * (t + 2 * T - 3 + d) + 4 * l - x + y →
        4 * d * z =
          d * ((1 - 2 * q) * t + H * (1 - 2 * q) - 1 + 2 * P) + t ^ 2 + (H + 2 * T - 4) * t + (2 * T - 3) * (H - 1) - x +
              y +
            4 * l := by
  sorry

theorem Letac.AffineRows.tail :
    ∀ (a b c k : ℝ),
      a < 0 → b ≤ 0 → c ≤ 0 → 0 ≤ k → 0 ≤ k * (k - 1) → a + b * k + c * (k * (k - 1)) / 2 < 0 := by
  sorry

theorem Letac.AffineRows.endpointGap :
    ∀ (a T l M N : ℝ),
      0 < a →
        a < 1 →
          T = 1 ∨ T = 2 →
            a ^ 4 - T * a ^ 3 + (l + T - 1) * a ^ 2 - M * a + N = 0 →
              -(max l (-l) + 4) < N - a * M ∧ N - a * M < max l (-l) + 4 := by
  sorry

theorem Letac.AffineRows.rootTest :
    ∀ (u a g x y c d : ℝ),
      g = a * (1 - a) → d * u = a * g - x * a - y * (1 - a) - c * g → d * u = -y + (y - x - c) * a + (1 + c) * a ^ 2 - a ^ 3 := by
  sorry

end