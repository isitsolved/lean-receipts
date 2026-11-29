module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt b8d5b900be23; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   TwinTheta.Rule6
--   TwinTheta.Rule5
--   TwinTheta.GoodT
--   TwinTheta.InWindowT
--   TwinTheta.omegaUpTo
--   TwinTheta.richertSum
--   TwinTheta.primesBelow'

theorem TwinTheta.corollary_cubes :
    TwinTheta.Rule6 →
      ∀ (k : ℕ),
        1 ≤ k →
          ∃ n,
            Odd n ∧
              k ^ 3 < n ∧
                n + 2 < (k + 1) ^ 3 ∧ ArithmeticFunction.cardFactors n + ArithmeticFunction.cardFactors (n + 2) ≤ 6 := by
  sorry

theorem TwinTheta.corollary_fifth :
    TwinTheta.Rule5 →
      ∀ (k : ℕ),
        1 ≤ k →
          ∃ n,
            Odd n ∧
              k ^ 5 < n ∧
                n + 2 < (k + 1) ^ 5 ∧ ArithmeticFunction.cardFactors n + ArithmeticFunction.cardFactors (n + 2) ≤ 5 := by
  sorry

theorem TwinTheta.rule6_upto :
    ∀ (m : ℕ), 4 ≤ m → m ≤ 1000000 → TwinTheta.GoodT 6 3 5 m := by
  sorry

theorem TwinTheta.good6_two :
    TwinTheta.GoodT 6 3 5 2 := by
  sorry

theorem TwinTheta.rule5_upto :
    ∀ (m : ℕ), 2 ≤ m → m ≤ 10000000 → TwinTheta.GoodT 5 4 5 m := by
  sorry

theorem TwinTheta.rule6_of_large :
    (∀ (m : ℕ), 1000000 < m → TwinTheta.GoodT 6 3 5 m) → TwinTheta.Rule6 := by
  sorry

theorem TwinTheta.rule5_of_large :
    (∀ (m : ℕ), 10000000 < m → TwinTheta.GoodT 5 4 5 m) → TwinTheta.Rule5 := by
  sorry

theorem TwinTheta.rule6_sharp :
    ¬TwinTheta.GoodT 6 3 5 3 := by
  sorry

theorem TwinTheta.rule6_one :
    ¬TwinTheta.GoodT 6 3 5 1 := by
  sorry

theorem TwinTheta.rule5_sharp :
    ¬TwinTheta.GoodT 5 4 5 1 := by
  sorry

theorem TwinTheta.cover_of_chainT :
    ∀ (P Q : ℕ) (c : ℕ → ℕ) (good : ℕ → Prop) (J : ℕ),
      (∀ j < J, TwinTheta.InWindowT P Q (c j) (c (j + 1)) ∧ good (c (j + 1))) →
        ∀ (m : ℕ), c 0 ≤ m → m < c J → ∃ n, TwinTheta.InWindowT P Q m n ∧ good n := by
  sorry

theorem TwinTheta.omegaUpTo_sound :
    ∀ (fuel n d k : ℕ),
      0 < n →
        2 ≤ d →
          (∀ (p : ℕ), Nat.Prime p → p ∣ n → d ≤ p) →
            TwinTheta.omegaUpTo fuel n d k = true → ArithmeticFunction.cardFactors n ≤ k := by
  sorry

theorem TwinTheta.pow_cardFactors_le :
    ∀ (n d : ℕ),
      0 < n → (∀ (p : ℕ), Nat.Prime p → p ∣ n → d ≤ p) → d ^ ArithmeticFunction.cardFactors n ≤ n := by
  sorry

theorem TwinTheta.richert_twin :
    ∀ (n r : ℕ) {y b : ℝ},
      1 < y →
        n ≠ 0 →
          ↑(n * (n + 2)) ≤ y ^ b →
            TwinTheta.richertSum (n * (n + 2)) y < ↑r + 1 - b →
              ArithmeticFunction.cardFactors n + ArithmeticFunction.cardFactors (n + 2) ≤ r := by
  sorry

theorem TwinTheta.exists_of_certificate :
    ∀ (A : Finset ℕ) (r K : ℕ) {y b M S U E2 : ℝ},
      1 < y →
        0 < ↑r + 1 - b →
          (∀ n ∈ A, n ≠ 0 ∧ ↑(n * (n + 2)) ≤ y ^ b ∧ n * (n + 2) ≤ 2 ^ K) →
            0 < M →
              M * S ≤ ↑A.card →
                ∑ p ∈ TwinTheta.primesBelow' y, (1 - Real.logb y ↑p) * ↑{n ∈ A | p ∣ n * (n + 2)}.card ≤ M * U →
                  ∑ p ∈ TwinTheta.primesBelow' y,
                        (1 - Real.logb y ↑p) * ∑ i ∈ Finset.Icc 2 K, ↑{n ∈ A | p ^ i ∣ n * (n + 2)}.card ≤
                      M * E2 →
                    0 < S - (U + E2) / (↑r + 1 - b) →
                      ∃ n ∈ A, ArithmeticFunction.cardFactors n + ArithmeticFunction.cardFactors (n + 2) ≤ r := by
  sorry

end