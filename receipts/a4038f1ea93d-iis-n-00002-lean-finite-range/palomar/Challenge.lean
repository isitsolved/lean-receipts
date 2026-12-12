module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a4038f1ea93d; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   IIS.Hit
--   IIS.checkBlock
--   IIS.Certificate
--   IIS.Dense
--   IIS.WindowInput
--   IIS.Target

theorem IIS.finite_range :
    ∀ (k n : ℕ),
      239 ≤ k → k ≤ 1005 → 2 * k ≤ n → n < k ^ 2 → ∃ p, Nat.Prime p ∧ k < 2 * p ∧ p ≤ k ∧ p ∣ n.choose k := by
  sorry

theorem IIS.large_example :
    ∀ (k n : ℕ),
      19999997000 ≤ k → k ≤ 20000000037 → 2 * k ≤ n → n < k ^ 2 → ∃ p, Nat.Prime p ∧ k < 2 * p ∧ p ≤ k ∧ p ∣ n.choose k := by
  sorry

theorem IIS.sharp :
    ¬IIS.Hit 238 8755 := by
  sorry

theorem IIS.block :
    ∀ {K U a k n : ℕ} {ps : List ℕ},
      Nat.Prime a →
        a ≤ K →
          U < 2 * a →
            (∀ p ∈ ps, Nat.Prime p ∧ a ≤ p ∧ p ≤ K) →
              IIS.checkBlock K U a ps = true → K ≤ k → k ≤ U → 2 * k ≤ n → n < k ^ 2 → IIS.Hit k n := by
  sorry

theorem IIS.determinant :
    ∀ {a p q r n K P Q R : ℤ},
      0 < a →
        a ≤ p →
          p < q →
            q < r →
              2 ∣ q - p →
                2 ∣ r - q →
                  0 ≤ n →
                    n < 4 * a ^ 2 →
                      0 < p * P - n ∧ p * P - n ≤ 2 * p - K →
                        0 < q * Q - n ∧ q * Q - n ≤ 2 * q - K →
                          0 < r * R - n ∧ r * R - n ≤ 2 * r - K →
                            (r - p) * (4 * (q - p) * (r - q) + 2 * r - K) < 2 * a → (r - q) * (P - Q) = (q - p) * (Q - R) := by
  sorry

theorem IIS.interpolation :
    ∀ {a b c A B C d m n : ℤ},
      d * (A - B) = m * (b - a) →
        d * (A - C) = m * (c - a) →
          d * (c - a) * (b * B - n) =
            d * (c - b) * (a * A - n) + d * (b - a) * (c * C - n) + m * (b - a) * (c - b) * (c - a) := by
  sorry

theorem IIS.chain_hit :
    ∀ {k n a f b c : ℕ}, IIS.Certificate k a f b c → 2 * k ≤ n → n < k ^ 2 → IIS.Hit k n := by
  sorry

theorem IIS.local_gaps :
    ∀ {k n G : ℕ},
      239 ≤ k → 2 * k ≤ n → n < k ^ 2 → 0 < G → 4 * G ^ 3 + 26 * G ^ 2 < k / 2 → IIS.Dense (k / 2) G → IIS.Hit k n := by
  sorry

theorem IIS.of_windows :
    ∀ {k n : ℕ}, 239 ≤ k → 2 * k ≤ n → n < k ^ 2 → IIS.WindowInput k → IIS.Hit k n := by
  sorry

theorem IIS.target_of_inputs :
    (∀ (k n : ℕ), 1006 ≤ k → k < 600000000 → 2 * k ≤ n → n < k ^ 2 → IIS.Hit k n) →
      (∀ (x : ℕ), 300000000 ≤ x → x < 10000000000 → IIS.Dense x 400) →
        (∀ (x : ℕ), 10000000000 ≤ x → x < 2000000000000 → IIS.Dense x 700) →
          (∀ (k : ℕ), 4000000000000 ≤ k → IIS.WindowInput k) → IIS.Target := by
  sorry

end