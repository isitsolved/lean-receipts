module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5e01eb7e3d1b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Letac.Quartic.bit
--   Letac.Quartic.change
--   Letac.Quartic.conv

theorem Letac.Quartic.threeLines :
    ∀ {K : Type u_1} [inst : Field K] (a b c u v w F X Z : K),
      (b - a) * (w - u) - (c - a) * (v - u) ≠ 0 →
        F + a * X + u * Z = 0 → F + b * X + v * Z = 0 → F + c * X + w * Z = 0 → F = 0 ∧ X = 0 ∧ Z = 0 := by
  sorry

theorem Letac.Quartic.collinear :
    ∀ {K : Type u_1} [inst : CommRing K] (a b c r s t u : K),
      have P := fun x => r + s * x + t * x ^ 2 + u * x ^ 3;
      (b - a) * (P c - P a) - (c - a) * (P b - P a) = (b - a) * (c - a) * (c - b) * (t + u * (a + b + c)) := by
  sorry

theorem Letac.Quartic.squareCoord :
    ∀ (a A B T L M N : ℝ),
      a ^ 4 = T * a ^ 3 + L * a ^ 2 + M * a + N →
        (a ^ 2 + A * a + B) ^ 2 = (T + 2 * A) * a ^ 3 + (L + A ^ 2 + 2 * B) * a ^ 2 + (M + 2 * A * B) * a + N + B ^ 2 := by
  sorry

theorem Letac.Quartic.mixedCoord :
    ∀ (a A B T L M N : ℝ),
      a ^ 4 = T * a ^ 3 + L * a ^ 2 + M * a + N →
        a ^ 2 * (a ^ 2 + A * a + B) = (T + A) * a ^ 3 + (L + B) * a ^ 2 + M * a + N := by
  sorry

theorem Letac.Quartic.orderCut :
    ∀ (p f : ℕ),
      f < p →
        p < 2 * f → 2 * p < 2 * f + p ∧ 3 * f < 2 * f + p ∧ 2 * f + p < 3 * p ∧ 2 * f + p < f + 2 * p ∧ 2 * f + p < 4 * f := by
  sorry

theorem Letac.Quartic.earlyParity :
    ∀ (T m A k r j : ℤ),
      1 ≤ T ∧ T ≤ 3 → m = 2 * r → T + 2 * A = 2 * m * k → 3 * (T + A) = 2 * j → False := by
  sorry

theorem Letac.Quartic.collision :
    ∀ (T m A k : ℤ), T + 2 * A - m ^ 2 = 2 * m * k → m % 2 = 1 → T % 2 = 1 := by
  sorry

theorem Letac.Quartic.earlyIndex :
    ∀ (T m A k j : ℤ) (p f : ℕ),
      1 ≤ T ∧ T ≤ 3 →
        (2 * p ≠ 3 * f ∨ m % 2 = 0 → m % 2 = 0 ∧ T + 2 * A = 2 * m * k ∧ 3 * (T + A) = 2 * j) → 2 * p = 3 * f ∧ m % 2 = 1 := by
  sorry

theorem Letac.Quartic.fourth :
    ∀ (T A : ℚ), (T + 2 * A) / 4 - 3 * (T + A) / 2 + T = -T / 4 - A := by
  sorry

theorem Letac.Quartic.noHalf :
    ∀ (T A r : ℤ), 1 ≤ T ∧ T ≤ 3 → T + 2 * A - 6 * (T + A) + 4 * T = 4 * r → False := by
  sorry

theorem Letac.Quartic.earlyChange :
    ∀ (s k i r d : ℚ),
      s ≠ 0 →
        Letac.Quartic.bit k →
          i = 1 ∨ i = -1 →
            Letac.Quartic.change r →
              Letac.Quartic.change d → s * i + (1 - k * s) * r = 0 → 2 * s * i = (2 * k * s - 1) * d → False := by
  sorry

theorem Letac.Quartic.equalCubic :
    ∀ (s i d : ℚ), s = 1 → i = 1 ∨ i = -1 → Letac.Quartic.change d → 2 * s * i = d → False := by
  sorry

theorem Letac.Quartic.simpleDigits :
    ∀ (s k l j d : ℚ),
      Letac.Quartic.bit k →
        Letac.Quartic.bit l →
          Letac.Quartic.bit j →
            Letac.Quartic.bit d →
              2 = l * s + j * (1 - k * s) →
                2 * s * (k + l) - 3 = (2 * k * s - 1) * d → k = 0 ∧ s = 1 ∧ l = 1 ∧ j = 1 ∧ d = 1 := by
  sorry

theorem Letac.Quartic.missingSecond :
    ∀ (l d q : ℚ),
      Letac.Quartic.bit l → Letac.Quartic.bit d → 2 = l + q → 2 * (1 + l) - 3 = d → l = 1 ∧ d = 1 ∧ q = 1 := by
  sorry

theorem Letac.Quartic.halfDigits :
    ∀ (l j : ℚ), Letac.Quartic.bit l → Letac.Quartic.bit j → 2 = l / 2 + j / 2 → False := by
  sorry

theorem Letac.Quartic.boundary :
    ∀ (x y : ℕ → ℚ) (f r s u v n : ℕ),
      f ∣ r →
        ¬f ∣ u →
          (∀ i < r, x i = 0) →
            (∀ i < s, y i = 0) →
              (∀ i < u, ¬f ∣ i → x i = 0) →
                (∀ i < v, ¬f ∣ i → y i = 0) →
                  ¬f ∣ n →
                    n ≤ u + s →
                      n ≤ r + v →
                        Letac.Quartic.conv x y n = (if n = u + s then x u * y s else 0) + if n = r + v then x r * y v else 0 := by
  sorry

end