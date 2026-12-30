module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5258f6102f61; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   BinaryHan.RangeOK
--   BinaryHan.hankel
--   BinaryHan.popcount
--   BinaryHan.binaryFactor
--   BinaryHan.binaryProduct

theorem BinaryHan.conjecture_2_12 :
    ∀ (c : ℤ),
      2 ≤ c →
        ∀ (n : ℕ),
          2 ≤ n →
            (Matrix.of fun i j =>
                  (PowerSeries.coeff (↑i + ↑j))
                    (PowerSeries.X *
                      ∏' (k : ℕ),
                        (1 + PowerSeries.C 2 * PowerSeries.X ^ 2 ^ k +
                          PowerSeries.C ↑c * PowerSeries.X ^ 2 ^ (k + 1)))).det ≠
              0 := by
  sorry

theorem BinaryHan.nonvanishing :
    ∀ {c : ℝ}, BinaryHan.RangeOK c → ∀ (n : ℕ), 2 ≤ n → BinaryHan.hankel c n ≠ 0 := by
  sorry

theorem BinaryHan.even_sign :
    ∀ {c : ℝ}, BinaryHan.RangeOK c → ∀ (m : ℕ), 1 ≤ m → 0 < (-1) ^ m * BinaryHan.hankel c (2 * m) := by
  sorry

theorem BinaryHan.odd_sign :
    ∀ {c : ℝ},
      BinaryHan.RangeOK c → ∀ (m : ℕ), 1 ≤ m → 0 < (-1) ^ (m + BinaryHan.popcount m) * BinaryHan.hankel c (2 * m + 1) := by
  sorry

theorem BinaryHan.quotient_bound :
    ∀ {c : ℝ},
      BinaryHan.RangeOK c →
        ∀ (m : ℕ),
          1 ≤ m →
            BinaryHan.hankel c (2 * m + 2) * BinaryHan.hankel c (2 * m) / BinaryHan.hankel c (2 * m + 1) ^ 2 ≤ -(c - 1) := by
  sorry

theorem BinaryHan.binary_hasProd :
    ∀ (c : ℝ), HasProd (BinaryHan.binaryFactor c) (BinaryHan.binaryProduct c) := by
  sorry

end