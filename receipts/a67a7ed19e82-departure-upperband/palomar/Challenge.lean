module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a67a7ed19e82; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Letac.Departure.minorSum

theorem Letac.Departure.upperBand :
    ∀ (c v j s k d u trZ trW trU L x q : ℤ),
      trZ = 3 - 2 * L →
        q = 3 * c + 3 * j + trZ * s + trW * k + trU * d + 2 * L * x + L * (u - 2 * x + v) →
          q = 3 * c + 3 * j + (3 - 2 * L) * s + trW * k + trU * d + L * (u + v) := by
  sorry

theorem Letac.Departure.thirdTrace :
    ∀ (L N U r trU : ℤ),
      3 - 6 * L - 3 * N - r * trU + (L * (U + 1) + 2 * L + 3 * N) - N = 3 - 3 * L - N - r * trU + L * U := by
  sorry

theorem Letac.Departure.noEarlyChange :
    ∀ (c t j₁ j₂ : ℤ),
      0 ≤ c ∧ c ≤ 1 →
        0 ≤ j₁ ∧ j₁ ≤ 1 → 0 ≤ j₂ ∧ j₂ ≤ 1 → 3 * t = j₁ + 2 * j₂ → j₁ + j₂ - c = 0 ∨ j₁ + j₂ - c = 1 → j₁ = c ∧ j₂ = c := by
  sorry

theorem Letac.Departure.removeReverse :
    ∀ (d t : ℤ), 0 ≤ d → t < 0 ∨ 3 < t → 0 ≤ t * d ∧ t * d ≤ 3 → d = 0 := by
  sorry

theorem Letac.Departure.changeDigit :
    ∀ (x y r j k n : ℤ),
      x = 0 ∨ x = 1 →
        y = 0 ∨ y = 1 →
          r = 0 ∨ r = 1 →
            x + y ≤ 1 →
              j = 0 ∨ j = 1 → k = 0 ∨ k = 1 → 4 ≤ n → r - x = j - n * k - y → r ≠ x → r - x = 1 ∧ y = 0 ∧ j = 1 ∧ k = 0 := by
  sorry

theorem Letac.Departure.noNegativeTrace :
    ∀ (d t l u : ℤ), 0 ≤ d → t ≤ -5 → l = 1 ∨ l = 2 → u ≤ 1 → 0 ≤ t * d + l * u → d = 0 := by
  sorry

theorem Letac.Departure.firstReverseError :
    ∀ (d t l u : ℤ),
      0 ≤ d →
        t = -5 ∨ t ≤ -7 →
          l = 1 ∨ l = 2 →
            u = 2 ∨ u = 3 → (d > 0 → 0 ≤ t * d + l * u) → (d = 0 → l * u ≤ 3) → l = 1 ∧ d = 0 ∨ l = 2 ∧ d = 1 ∧ t = -5 := by
  sorry

theorem Letac.Departure.forceUnit :
    ∀ (j q k : ℤ), j ≤ 1 → 0 ≤ k → q = 0 → k = j + q - 1 → j = 1 := by
  sorry

theorem Letac.Departure.separated :
    ∀ (u pk q : ℤ), 0 ≤ pk → pk = -u → 0 ≤ q → q = -1 + u → False := by
  sorry

theorem Letac.Departure.contact :
    ∀ (q d e z v m b pk fk c : ℤ),
      q ≤ 3 →
        d ≥ 1 →
          e ≥ 0 →
            v ≥ 0 →
              m ≥ 0 → b ≥ 0 → fk ≥ 0 → c ≤ 1 → c = fk + pk - 2 → pk = m + b - z → q = 2 * d + 2 * e + v + z + 5 → False := by
  sorry

theorem Letac.Departure.belowContact :
    ∀ (M D A B : ℤ),
      B = D - A →
        M ^ 2 + 5 * M * D + 5 * D ^ 2 - 4 * A * D + 3 * A ^ 2 - (B ^ 2 - 2 * A * B) = M ^ 2 + 5 * M * D + 4 * D ^ 2 := by
  sorry

theorem Letac.Departure.shiftCut :
    ∀ (f e m : ℤ),
      2 * f < e → e < m → m < 3 * f → 4 * f < 2 * e ∧ e + 2 * f < 2 * e ∧ m + f < 2 * e ∧ m + 2 * f < m + e := by
  sorry

theorem Letac.Departure.secondSymmetric :
    ∀ (A M D : ℤ),
      Letac.Departure.minorSum (-A) (-D) (M + D) (M + D) (-A + D) (-M - 2 * D) (-D) (M + D) (-A + D) =
        M ^ 2 + 5 * M * D + 5 * D ^ 2 - 4 * A * D + 3 * A ^ 2 := by
  sorry

theorem Letac.Departure.firstCompletion :
    ∀ (l t v u q : ℤ),
      l = 1 ∨ l = 2 → t ≤ -5 → v ≤ 1 → q ≤ 3 → q = 3 - t - l * v + l * u → u < 0 := by
  sorry

theorem Letac.Departure.thirdSigns :
    ∀ (u pk fs : ℤ), 0 ≤ pk → 0 ≤ fs → pk = -u → fs = u → u = 0 := by
  sorry

end