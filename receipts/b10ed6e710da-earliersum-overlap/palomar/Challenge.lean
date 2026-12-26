module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt b10ed6e710da; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Letac.EarlierSum.overlap :
    ∀ (P F R : ℤ), P = 0 → F = 0 → 0 ≤ R → R = P + F - 1 → False := by
  sorry

theorem Letac.EarlierSum.pairOrder :
    ∀ (m m₁ r r₁ i s z t n : ℤ),
      n = 2 ∨ n = 3 →
        0 ≤ i → 0 ≤ s → 0 ≤ z → 0 ≤ t → i + s + z = 1 + n * (m₁ - m) → i + t = 1 + n * (r₁ - r) → m ≤ m₁ ∧ r ≤ r₁ := by
  sorry

theorem Letac.EarlierSum.endpoint :
    ∀ (b B M l g : ℝ),
      0 < b → b < 1 / 10 → -1 ≤ l ∧ l ≤ 1 → -1 ≤ g ∧ g ≤ 1 → B = b * ((2 - b) * l + g - M) → 0 < B → 10 * B < 3 - M := by
  sorry

theorem Letac.EarlierSum.eliminate :
    ∀ (V C t d A l x M j y G : ℝ),
      V * j = C - M →
        3 * M = (5 - t) * l - V * y - 4 * x - d * A →
          3 * d * j - (1 + t) * l + 2 * x + G * y + d * (2 * A - 3) = 0 →
            d * (3 * C - (5 - t) * l + 4 * x + d * A) + V * (-(1 + t) * l + 2 * x + d * (2 * A - 3) + (G + d) * y) = 0 := by
  sorry

theorem Letac.EarlierSum.divisor :
    ∀ (a b c d V x : ℤ),
      8 * (2 * d + V) * x + a * d ^ 2 + b * d + c = 0 → 2 * d + V ∣ V ^ 2 * a - 2 * V * b + 4 * c := by
  sorry

theorem Letac.EarlierSum.quadraticTail :
    ∀ (a b c n : ℝ),
      a < 0 → a + b + c ≤ a → a + 2 * b + 4 * c - (a + b + c) ≤ a + b + c - a → 1 ≤ n → a + b * n + c * n ^ 2 < 0 := by
  sorry

theorem Letac.EarlierSum.largeH :
    ∀ (b H u v w : ℝ),
      0 < b →
        b < 1 / 10 →
          0 < u → v = 1 - (1 - b) * b - u → w = v - (1 - b) * b - H * b → (1 + b) * u + (1 - b) * w < 2 * b * v → 6 < H := by
  sorry

theorem Letac.EarlierSum.traceOrder :
    ∀ (k z D E G : ℝ),
      0 ≤ k → D ≤ 0 → 0 < E → 0 ≤ G → E + (z - 1) * G + (k - 2 * z + 2) * D = 0 → 2 * z ≤ k + 2 := by
  sorry

theorem Letac.EarlierSum.secondary :
    ∀ (H k h : ℝ),
      7 ≤ H → 0 ≤ k → 0 ≤ h → 2 * H ^ 2 + H * (-3 + 3 * k + h) + 4 * k ^ 2 - 9 * k - 5 * h - 22 ≤ 0 → False := by
  sorry

theorem Letac.EarlierSum.boundedCounts :
    ∀ (m h k : ℤ),
      0 ≤ m → 0 ≤ h → 0 ≤ k → 5 * (k + m * h) < 35 + 3 * m → h ≥ 1 ∨ m < k → m ≤ 17 ∧ k ≤ 17 ∧ (m = 0 ∨ h ≤ 17) := by
  sorry

theorem Letac.EarlierSum.nonnegative :
    ∀ (m k W M : ℝ),
      1 ≤ k → k < m → 3 * m ≤ W → -(k + 6) * m - 2 ≤ W * M → M < 3 - 5 * (1 + k) → False := by
  sorry

theorem Letac.EarlierSum.negativeBound :
    ∀ (m k z W M : ℝ),
      1 ≤ k →
        k + 1 ≤ m → 0 ≤ z → 3 * m + 2 ≤ W → 4 * (m - k) ≤ W → W * -M ≤ 2 * (m - k) * z + 8 * m + k + 6 → -M ≤ z / 2 + 3 := by
  sorry

theorem Letac.EarlierSum.largeZ :
    ∀ (k z M : ℤ), 10 * (k + 1) + 1 < -2 * M → -2 * M ≤ z + 6 → 10 * k + 6 ≤ z := by
  sorry

theorem Letac.EarlierSum.lowerP :
    ∀ (m k z p : ℝ),
      1 ≤ k → 10 * k + 6 ≤ m → 2 * (m - k) * (z - p) ≤ m * (k + 8) → z - k - 9 / 2 ≤ p := by
  sorry

theorem Letac.EarlierSum.roundP :
    ∀ (k z p : ℤ), 2 * z - 2 * k - 9 ≤ 2 * p → z - k - 4 ≤ p := by
  sorry

theorem Letac.EarlierSum.negative :
    ∀ (k z p : ℝ), 1 ≤ k → 10 * k + 6 ≤ z → z - k - 4 ≤ p → (1 + k) * p < z + 5 → False := by
  sorry

end