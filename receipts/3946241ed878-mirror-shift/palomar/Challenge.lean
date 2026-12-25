module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3946241ed878; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Letac.Mirror.shift :
    ∀ (a u v w E H i j r z p : ℝ),
      have b := 1 - a;
      have g := a * b;
      have y := u + E * a;
      have q := w + H * b;
      have M := i * a + j * b + r * u + z * w + p * g + a * v + b * u;
      M = (i - E * r) * a + (j - H * z) * b + r * y + z * q + (p - E) * g + a * v + b * y ∧
        M + a * w = (i - E * r) * a + (j - H * z) * b + r * y + z * q + (p - E - H) * g + a * v + b * y + a * q := by
  sorry

theorem Letac.Mirror.firstCut :
    ∀ (a y : ℝ), 0 < a → a < 1 / 8 → a < y → a < a * (1 - a * (1 - a)) + (1 - 2 * a) * y := by
  sorry

theorem Letac.Mirror.nextCut :
    ∀ (a w D p : ℝ), 0 < a → a < 1 / 8 → 0 < D → 1 ≤ p → a < D + a * w + p * (a * (1 - a)) ∨ w ≤ a := by
  sorry

theorem Letac.Mirror.moderate :
    ∀ (a n I P : ℝ),
      1 / 8 ≤ a → a < 1 / 2 → P * a * (1 - a) < 1 → 0 ≤ I → I * a < 1 → n / 2 - 9 / 2 ≤ P + I → I < 8 ∧ n < 46 := by
  sorry

theorem Letac.Mirror.small :
    ∀ (a n I P : ℝ),
      0 < a → a < 1 / 8 → P * a * (1 - a) < 1 → I * a < 1 → n / 2 - 9 / 2 ≤ P + I → n * a < 11 / 2 := by
  sorry

theorem Letac.Mirror.deltaUpper :
    ∀ (a y E l c D : ℝ),
      0 < a →
        a < 1 / 8 →
          0 ≤ c →
            1 ≤ E → E * a < y → 1 ≤ l → (l - 2 * a) * y = (c + a) * (a * (1 - a)) - (1 + D) * a → (l - 1 / 4) * E < c - D := by
  sorry

theorem Letac.Mirror.deltaLower :
    ∀ (a y p D : ℝ),
      0 < a →
        a < 1 / 8 → 0 ≤ p → y < 1 - a * (1 - a) → (1 - 2 * a) * y = 1 - (1 + D) * a + (a - p) * (a * (1 - a)) → 1 < D + p := by
  sorry

theorem Letac.Mirror.determinantCases :
    ∀ (s r R S Z N : ℤ),
      0 ≤ s ∧ s ≤ 1 →
        0 ≤ r ∧ r ≤ 1 →
          0 ≤ R ∧ 0 ≤ S ∧ 0 ≤ Z →
            -11 ≤ N ∧ N ≤ 11 →
              4 * N = (-r + R - S) * (s - 1) - (1 + r) * (-s + S + Z) →
                s = 0 ∧ r = 0 ∧ R + Z ≤ 44 ∨ s = 0 ∧ r = 1 ∧ R + S + 2 * Z ≤ 45 ∨ s = 1 ∧ S + Z ≤ 45 := by
  sorry

theorem Letac.Mirror.eliminateI :
    ∀ (I m n c : ℝ),
      0 ≤ I → 1 ≤ n → c ≤ 8 → 12 * n * I < m + c * I + 36 → (12 * n - c) * I < m + 36 ∧ 4 * I < m + 36 := by
  sorry

theorem Letac.Mirror.negRoot :
    ∀ (a I N M K : ℝ),
      0 < a → I * a < 1 → N < 0 → K * a < 3 → N = M * a - K * a ^ 2 → -N * I < -M + 3 := by
  sorry

theorem Letac.Mirror.opposite :
    ∀ (q j a : ℝ),
      0 < a → a < 1 → 0 ≤ j → -9 / 2 ≤ q → j * (1 - a) + q * (a * (1 - a)) ≤ (2 + a) * (a * (1 - a)) → q < 3 ∧ j < 8 := by
  sorry

theorem Letac.Mirror.digit :
    ∀ (T L U J : ℤ),
      1 ≤ T ∧ T ≤ 2 →
        0 ≤ U ∧ U ≤ 1 →
          0 ≤ J ∧ J ≤ 1 →
            (3 - 2 * T) * (J - 1) = T - 2 * L - T * U ∨ (3 - 2 * T) * (J - U) = 2 * L - T + T * U → L = 0 ∨ L = 1 := by
  sorry

theorem Letac.Mirror.sharedIndex :
    ∀ (f x h y : ℕ),
      f < h → 0 < y → 2 * f + x = 2 * h + y → 2 * (h - f) < x ∧ y < x ∧ h + y < f + x := by
  sorry

theorem Letac.Mirror.pureRow :
    ∀ (i j r s z p E : ℕ),
      s + z + j = 1 → i = E * s + j → r = s → p = s + 2 * z → 0 < z → i = 0 ∧ j = 0 ∧ r = 0 ∧ s = 0 ∧ p = 2 ∧ z = 1 := by
  sorry

theorem Letac.Mirror.nextZero :
    ∀ (a E u : ℝ),
      0 < a → a < 1 / 8 → 0 < u → E ≤ 4 → a < a * (1 - a * (1 - a) - E * a) + (1 - 2 * a) * u + a * (1 - 2 * a * (1 - a)) := by
  sorry

theorem Letac.Mirror.boundLast :
    ∀ (a Z : ℝ),
      0 < a → a < 1 / 8 → 0 ≤ Z → Z * (1 - 2 * a * (1 - a)) < 4 + 2 * (1 / 8 + 3 / 2 * (11 / 2 + 1 / 8) / 2) → Z < 21 := by
  sorry

end