module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt add66a04085c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   TwinAnalysis.GoodWindow
--   TwinAnalysis.R7Rule
--   TwinAnalysis.InWindow
--   TwinAnalysis.omegaRem
--   TwinAnalysis.richertSum
--   TwinAnalysis.primesBelow'

theorem TwinAnalysis.r7_sharp :
    ¬TwinAnalysis.GoodWindow 241 := by
  sorry

theorem TwinAnalysis.r7_upto :
    ∀ (m : ℕ), 242 ≤ m → m ≤ 100000 → TwinAnalysis.GoodWindow m := by
  sorry

theorem TwinAnalysis.r7Rule_of_large :
    (∀ (m : ℕ), 100000 < m → TwinAnalysis.GoodWindow m) → TwinAnalysis.R7Rule := by
  sorry

theorem TwinAnalysis.cover_of_chain :
    ∀ (c : ℕ → ℕ) (good : ℕ → Prop) (J : ℕ),
      (∀ j < J, TwinAnalysis.InWindow (c j) (c (j + 1)) ∧ good (c (j + 1))) →
        ∀ (m : ℕ), c 0 ≤ m → m < c J → ∃ n, TwinAnalysis.InWindow m n ∧ good n := by
  sorry

theorem TwinAnalysis.omegaRem_sound :
    ∀ (fuel n d k r : ℕ),
      0 < n →
        2 ≤ d →
          (∀ (p : ℕ), Nat.Prime p → p ∣ n → d ≤ p) →
            TwinAnalysis.omegaRem fuel n d k = some r → ArithmeticFunction.cardFactors n + r ≤ k := by
  sorry

theorem TwinAnalysis.richert_twin :
    ∀ (n r : ℕ) {y b : ℝ},
      1 < y →
        n ≠ 0 →
          ↑(n * (n + 2)) ≤ y ^ b →
            TwinAnalysis.richertSum (n * (n + 2)) y < ↑r + 1 - b →
              ArithmeticFunction.cardFactors n + ArithmeticFunction.cardFactors (n + 2) ≤ r := by
  sorry

theorem TwinAnalysis.exists_of_certificate :
    ∀ (A : Finset ℕ) (r K : ℕ) {y b M S U E2 : ℝ},
      1 < y →
        0 < ↑r + 1 - b →
          (∀ n ∈ A, n ≠ 0 ∧ ↑(n * (n + 2)) ≤ y ^ b ∧ n * (n + 2) ≤ 2 ^ K) →
            0 < M →
              M * S ≤ ↑A.card →
                ∑ p ∈ TwinAnalysis.primesBelow' y, (1 - Real.logb y ↑p) * ↑{n ∈ A | p ∣ n * (n + 2)}.card ≤ M * U →
                  ∑ p ∈ TwinAnalysis.primesBelow' y,
                        (1 - Real.logb y ↑p) * ∑ i ∈ Finset.Icc 2 K, ↑{n ∈ A | p ^ i ∣ n * (n + 2)}.card ≤
                      M * E2 →
                    0 < S - (U + E2) / (↑r + 1 - b) →
                      ∃ n ∈ A, ArithmeticFunction.cardFactors n + ArithmeticFunction.cardFactors (n + 2) ≤ r := by
  sorry

theorem TwinAnalysis.corollary_squares :
    TwinAnalysis.R7Rule →
      ∀ (k : ℕ),
        2 ≤ k →
          ∃ n,
            k ^ 2 < n ∧
              n + 2 < (k + 1) ^ 2 ∧ Odd n ∧ ArithmeticFunction.cardFactors n + ArithmeticFunction.cardFactors (n + 2) ≤ 7 := by
  sorry

theorem TwinAnalysis.corollary_p3 :
    TwinAnalysis.R7Rule →
      ∀ (m : ℕ), 1 ≤ m → ∃ t, m < t ∧ 16 * (t - (m + 2)) ^ 2 ≤ m ∧ ArithmeticFunction.cardFactors t ≤ 3 := by
  sorry

theorem TwinAnalysis.corollary_p3_squares :
    TwinAnalysis.R7Rule →
      ∀ (k : ℕ), 1 ≤ k → ∃ t, k ^ 2 < t ∧ t < (k + 1) ^ 2 ∧ ArithmeticFunction.cardFactors t ≤ 3 := by
  sorry

end