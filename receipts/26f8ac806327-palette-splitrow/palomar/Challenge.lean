module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 26f8ac806327; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Letac.Palette.splitRow :
    ∀ (a w z x k m n t r : ℝ),
      (1 - a) * x + a * (w - x) + m * x + n * (w - x) + t * (z - k * x) = r →
        (1 + m - n - t * k - 2 * a) * x = r - a * w - n * w - t * z := by
  sorry

theorem Letac.Palette.otherSplit :
    ∀ (a w z x k m n t r : ℝ),
      (1 - a) * (w - x) + a * x + m * x + n * (w - x) + t * (z - k * x) = r →
        (1 + m - n - t * k - 2 * (1 - a)) * x = r - (1 - a) * w - n * w - t * z := by
  sorry

theorem Letac.Palette.mass :
    ∀ (M x r n w t z eps : ℝ),
      |x| ≤ 1 → |r| ≤ 1 → 0 ≤ n → 0 ≤ t → eps ≤ w → eps ≤ z → M * x = r - n * w - t * z → eps * (n + t) ≤ 1 + |M| := by
  sorry

theorem Letac.Palette.conjugateBound :
    ∀ (d h s B c eps n t : ℝ),
      0 < s →
        0 < c →
          0 < eps →
            0 ≤ B →
              0 ≤ h → c * s ≤ d → eps * (n + t) ≤ 3 * s → d * h ≤ B * (1 + n + t) → 1 ≤ s → c * eps * h ≤ B * (eps + 3) := by
  sorry

theorem Letac.Palette.largeParameter :
    ∀ (D M A : ℝ), 0 ≤ A → 4 * A + 1 ≤ M → M ≤ D + 2 * A → 1 + M ≤ 2 * D := by
  sorry

theorem Letac.Palette.traceBox :
    ∀ (U V W t i j d k : ℝ),
      0 ≤ t → t ≤ d → 0 ≤ i → 0 ≤ j → U + i * t + k ≤ d → V + j * (d - t) + k ≤ d → U + V = W → W - d + k ≤ U ∧ U ≤ d - k := by
  sorry

theorem Letac.Palette.determinant :
    ∀ (a : ℝ) (H I j d : ℚ), d ≠ 0 → (∀ (q : ℚ), a ≠ ↑q) → 2 * I - j * H = d → ↑I - a * ↑H ≠ 0 := by
  sorry

theorem Letac.Palette.solveSlope :
    ∀ (H I a x y realRow traceRow : ℝ),
      x + a * y = realRow → H * x + I * y = traceRow → I - a * H ≠ 0 → y = (traceRow - H * realRow) / (I - a * H) := by
  sorry

theorem Letac.Palette.solveOffset :
    ∀ (H I a x y realRow traceRow : ℝ),
      x + a * y = realRow → H * x + I * y = traceRow → I - a * H ≠ 0 → x = (I * realRow - a * traceRow) / (I - a * H) := by
  sorry

theorem Letac.Palette.earlyDigits :
    ∀ (i j k : ℤ), i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0 → k = 0 → i = j → j ≠ 0 := by
  sorry

theorem Letac.Palette.responseDigits :
    ∀ (i j k : ℤ), j = 0 ∨ j = 1 → k ≠ 0 ∨ i ≠ j ∨ j ≠ 2 := by
  sorry

theorem Letac.Palette.height :
    ∀ (m beta x r n w t z eps d h B c : ℝ),
      |x| ≤ 1 →
        |r| ≤ 1 →
          0 ≤ n →
            0 ≤ t →
              eps ≤ w →
                eps ≤ z →
                  |2 * beta| ≤ 2 →
                    (m - 2 * beta) * x = r - n * w - t * z →
                      0 < c →
                        0 < eps → 0 ≤ B → 0 ≤ h → c * (1 + |m|) ≤ d → d * h ≤ B * (1 + n + t) → c * eps * h ≤ B * (eps + 3) := by
  sorry

theorem Letac.Palette.eliminatePartner :
    ∀ (u v w d i j k X Y Z a : ℝ),
      u + v = w → i * u + j * v + k * d = X + Y * a + Z * a ^ 2 → (i - j) * u + k * d = X + Y * a + Z * a ^ 2 - j * w := by
  sorry

theorem Letac.Palette.combine :
    ∀ (a u w d R l i j k X Y Z : ℝ),
      d = R + (2 * a - l) * u →
        i * u + j * (w - u) + k * d = X + Y * a + Z * a ^ 2 →
          (2 * k * a + (i - j - k * l)) * u = X + Y * a + Z * a ^ 2 - j * w - k * R := by
  sorry

theorem Letac.Palette.thirdRow :
    ∀ (a u w d r m n : ℝ),
      u * (1 - a) + a * (w - u) + m * u + n * (w - u) + d = r → d = r - (a + n) * w + (2 * a - (1 + m - n)) * u := by
  sorry

end