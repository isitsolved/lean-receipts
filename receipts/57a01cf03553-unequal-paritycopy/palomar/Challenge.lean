module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 57a01cf03553; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Letac.Unequal.parityCopy :
    ∀ (s s₀ z z₀ q : ℤ),
      0 ≤ s ∧ s ≤ 1 → 0 ≤ s₀ ∧ s₀ ≤ 1 → s + 2 * z - 2 * q = s₀ + 2 * z₀ → s = s₀ ∧ z - q = z₀ := by
  sorry

theorem Letac.Unequal.oddMixed :
    ∀ (T μ I s γ k m : ℤ),
      T = 1 ∨ T = 2 → -1 ≤ μ ∧ μ ≤ 1 → 2 * k = μ * T + I → 4 * m = μ ^ 2 * T + 2 * μ * I + 4 * s * γ → μ = 0 ∧ 2 * k = I := by
  sorry

theorem Letac.Unequal.seventhParity :
    ∀ (T μ I s γ k n : ℤ),
      T = 1 ∨ T = 2 → μ = -1 ∨ μ = 1 → 2 * k = μ * T + I → 2 * n = 3 * (μ ^ 2 * T + 2 * μ * I + 4 * s * γ) → T = 2 ∧ 2 ∣ I := by
  sorry

theorem Letac.Unequal.evenMiddle :
    ∀ (A B D I s μ M x y : ℤ),
      2 * x = μ * A + s * D → 2 * y = μ * B + D + s * I → M = A - I - s * B → 2 ∣ I → 2 ∣ μ * M := by
  sorry

theorem Letac.Unequal.mixedRestriction :
    ∀ (p q e t δ σ : ℤ),
      e = 1 ∨ e = -1 →
        δ = 0 ∨ δ = -1 →
          -1 ≤ p ∧ p ≤ 1 →
            -1 ≤ σ ∧ σ ≤ 1 →
              p - q = (2 * t + δ) * e → σ = 2 * p - (3 * t + δ) * e → -1 ≤ t ∧ t ≤ 1 ∧ q = p - (2 * t + δ) * e := by
  sorry

theorem Letac.Unequal.fourthBit :
    ∀ (i j S C k e : ℤ),
      S = 0 ∨ S = 1 → k = 0 ∨ k = 1 → C = 1 + 2 * k - S → e - i - j + (S + k) * (C - 1 - k) = 0 → e = i + j + S - k := by
  sorry

theorem Letac.Unequal.mixedDivisor :
    ∀ (C D s t d γ : ℤ), D + s * t + C * t = C * t + d * γ → d ∣ D + s * t := by
  sorry

theorem Letac.Unequal.fieldPolynomial :
    ∀ (a V t z A B C d s : ℝ),
      a ^ 3 = A + B * a + C * a ^ 2 + d * V →
        (a - s) * (V - t) = z → (a - s) * (a ^ 3 - C * a ^ 2 - B * a - A - d * t) - d * z = 0 := by
  sorry

theorem Letac.Unequal.transferFourth :
    ∀ (I j R W β e i₀ j₀ S A B d D t ν s w r k : ℤ),
      j + β * W + e + (S + k) * A - (r - ν * w) * D = 1 →
        I - j - e * (1 + k) + i₀ + j₀ + (S + k) * (1 + B) + β * w - (r - ν * w) * t = 0 →
          R + ν * W + (S + k) * d + ν * s * w + (1 - s) * r = 0 →
            j + β * W = 1 - e - (S + k) * A + (r - ν * w) * D ∧
              I + β * W =
                  1 - e - (S + k) * A + (r - ν * w) * D + e * (1 + k) - i₀ - j₀ - (S + k) * (1 + B) - β * w +
                    (r - ν * w) * t ∧
                R + ν * W = -(S + k) * d - ν * s * w - (1 - s) * r := by
  sorry

theorem Letac.Unequal.transferCounts :
    ∀ (r w d ν : ℤ),
      0 ≤ r → 0 ≤ w → -5 ≤ d ∧ d ≤ 5 → d = -r - ν * w → ν = 1 ∨ ν = -1 ∧ (r ≤ 1 ∨ w ≤ 1) → r ≤ 6 ∧ w ≤ 6 := by
  sorry

theorem Letac.Unequal.primaryDifferences :
    ∀ (V d x h I J s z r R W P Q i j k : ℤ),
      3 * d + 1 - 2 * V + x + I - h - J = 0 →
        (s + k + 2 * z) * d + r - V + R + i - P - W - j + Q = 0 →
          I - J = 2 * V - 3 * d - 1 - x + h ∧ i - j = V - (s + k + 2 * z) * d - r - R + P + W - Q := by
  sorry

theorem Letac.Unequal.primaryProjection :
    ∀ (C D y h μ s z i j S W Q k : ℤ),
      3 * C - 3 - 2 * k - D + y + 2 * h - D - 2 * μ = 0 →
        (s + k) * (C - 1 - k) + 2 * z * (C - 1) - z * D - i - j + S + 2 * (W + j - Q) - μ = 0 →
          2 * ((s + k) * (C - 1 - k) + 2 * z * (C - 1) - z * D - (i + j) + S + 2 * (W + j - Q)) =
            3 * C - 3 - 2 * k - 2 * D + y + 2 * h := by
  sorry

theorem Letac.Unequal.betweenMultiples :
    ∀ (m v : ℝ) (n k : ℤ), 0 < v → ↑k * v < m → m < (↑k + 1) * v → m ≠ ↑n * v := by
  sorry

theorem Letac.Unequal.incompatible :
    ∀ (i j x y : ℤ), 0 ≤ j → x * y = 0 → x - 2 * i = 1 ∨ x - 2 * i = -1 → 0 < y - 2 * j → False := by
  sorry

theorem Letac.Unequal.additionOverflow :
    ∀ (a s w : ℝ), a < 1 → s ≤ -1 → 0 < w → (a - s) * w = a → 1 < 1 - a + (1 - 2 * s) * w := by
  sorry

theorem Letac.Unequal.fifthRow :
    ∀ (a b c w : ℝ),
      b = 1 - a → c = b ^ 2 → w = b ^ 3 → w * (1 + a) = a → 1 - (a * w + a * w + a * c + b * w) = b - c + w := by
  sorry

end