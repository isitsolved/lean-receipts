module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 4d83d2a306a6; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ATGBreakthroughs.Path13.frobeniusNorm
--   ATGBreakthroughs.Path13.matrixLocalLoss
--   ATGBreakthroughs.Path13.vandermondeProd
--   ATGBreakthroughs.Path13.spectralTwoLayerGain

theorem ATGBreakthroughs.Path13.hadamard_det_frobenius_bound :
    ∀ {s : ℕ},
      1 ≤ s → ∀ (M : Matrix (Fin s) (Fin s) ℝ), |M.det| ≤ (ATGBreakthroughs.Path13.frobeniusNorm M / √↑s) ^ s := by
  sorry

theorem ATGBreakthroughs.Path13.atg_two_error_minor_divisibility :
    ∀ {s b q R : ℕ},
      R ≤ s →
        ∀ (Z G : Matrix (Fin s) (Fin s) ℝ) (Zint Gint : Matrix (Fin s) (Fin s) ℤ),
          (∀ (i j : Fin s), Z i j = 2 ^ (-↑b) * ↑(Zint i j)) →
            (∀ (i j : Fin s), G i j = 2 ^ ↑q * ↑(Gint i j)) →
              Module.finrank ℝ ↥(Submodule.span ℝ (Set.range Z)) ≤ R →
                (Z + G).det ≠ 0 → 2 ^ (↑q * ↑(s - R) - ↑b * ↑R) ≤ |(Z + G).det| := by
  sorry

theorem ATGBreakthroughs.Path13.atg_simultaneous_matrix_adelic_comparison :
    ∀ {q : ℕ},
      1 ≤ q →
        ∀ (d : Fin q → ℕ),
          (∀ (j : Fin q), 0 < d j) →
            ∀ (S : Finset ℕ),
              (∀ p ∈ S, Nat.Prime p) →
                ∀ {lam : ℝ},
                  0 < lam → ∑ p ∈ S, ATGBreakthroughs.Path13.matrixLocalLoss d p lam ≤ lam / ↑q * Real.log ↑(∏ j, d j) := by
  sorry

theorem ATGBreakthroughs.Path13.erh_vandermonde_prime_pow_dvd :
    ∀ (M : ℕ) (y : Fin (M + 1) → ℤ) {p : ℕ},
      Nat.Prime p → ↑p ^ ∑ j ∈ Finset.Icc 1 M, j / p ∣ ATGBreakthroughs.Path13.vandermondeProd M y := by
  sorry

theorem ATGBreakthroughs.Path13.spectralTwoLayerGain_properties :
    (∀ (T c : ℝ),
        1 < T → 0 ≤ c → ATGBreakthroughs.Path13.spectralTwoLayerGain T c 0 = 0) ∧
      (∀ (T c d : ℝ),
          1 < T → 0 ≤ d → d ≤ c → (ATGBreakthroughs.Path13.spectralTwoLayerGain T c d = d ↔ (T + 1) * d ≤ 2 * c)) ∧
        (∀ (p : ℕ),
            Nat.Prime p →
              ATGBreakthroughs.Path13.spectralTwoLayerGain 2 (2 * Real.log ↑p) (Real.log ↑p) = Real.log ↑p ∧
                ATGBreakthroughs.Path13.spectralTwoLayerGain 3 (2 * Real.log ↑p) (Real.log ↑p) = Real.log ↑p ∧
                  ATGBreakthroughs.Path13.spectralTwoLayerGain 2 (3 * Real.log ↑p) (2 * Real.log ↑p) = 2 * Real.log ↑p) ∧
          ∀ (p m : ℕ),
            Nat.Prime p →
              2 ≤ m →
                0 < ATGBreakthroughs.Path13.spectralTwoLayerGain 2 (↑m * Real.log ↑p) (↑(m - 1) * Real.log ↑p) ∧
                  ATGBreakthroughs.Path13.spectralTwoLayerGain 2 (↑m * Real.log ↑p) (↑(m - 1) * Real.log ↑p) ≤
                    ↑(m - 1) * Real.log ↑p := by
  sorry

theorem ATGBreakthroughs.Path13.erdos677_blockDefect_factorization_exact :
    ∀ (n : ℕ) {k p : ℕ},
      1 ≤ k →
        Nat.Prime p →
          (ATGBreakthroughs.Path11.blockDefect n k).factorization p =
            ∑ r ∈ Finset.Icc 1 (Nat.log p k), ((n + k) / p ^ r - n / p ^ r - 1) := by
  sorry

theorem ATGBreakthroughs.Path13.erdos677_master_quotient_divisibility :
    ∀ {n m k : ℕ},
      1 ≤ k →
        n < m →
          ATGBreakthroughs.Path11.blockLcm n k = ATGBreakthroughs.Path11.blockLcm m k →
            ∃ A B,
              1 ≤ A ∧
                A < B ∧
                  A.Coprime B ∧
                    A * B ∣ ATGBreakthroughs.Path11.blockLcm 0 k / k ∧
                      A * ATGBreakthroughs.Path11.blockProd m k = B * ATGBreakthroughs.Path11.blockProd n k ∧
                        (m + 1) ^ k < ATGBreakthroughs.Path11.blockLcm 0 k / k * (n + k) ^ k := by
  sorry

theorem ATGBreakthroughs.Path13.erdos677_k6_four_curves_classification :
    ∀ {n m : ℕ},
      n < m →
        ATGBreakthroughs.Path11.blockLcm n 6 = ATGBreakthroughs.Path11.blockLcm m 6 →
          ATGBreakthroughs.Path11.blockProd m 6 = 2 * ATGBreakthroughs.Path11.blockProd n 6 ∨
            ATGBreakthroughs.Path11.blockProd m 6 = 5 * ATGBreakthroughs.Path11.blockProd n 6 ∨
              ATGBreakthroughs.Path11.blockProd m 6 = 10 * ATGBreakthroughs.Path11.blockProd n 6 ∨
                2 * ATGBreakthroughs.Path11.blockProd m 6 = 5 * ATGBreakthroughs.Path11.blockProd n 6 := by
  sorry

theorem ATGBreakthroughs.Path13.erdos677_difference_block_divisibility :
    ∀ {n m k l : ℕ},
      1 ≤ k →
        1 ≤ l →
          n + k ≤ m →
            ATGBreakthroughs.Path11.blockLcm n k = ATGBreakthroughs.Path11.blockLcm m l →
              ATGBreakthroughs.Path11.blockLcm n k ∣ ATGBreakthroughs.Path11.blockLcm (m - n - k) (k + l - 1) := by
  sorry

theorem ATGBreakthroughs.Path13.erdos677_no_prime_power_gt_upper :
    ∀ {n m k l p a : ℕ},
      1 ≤ k →
        Nat.Prime p →
          n + k < p ^ a →
            m < p ^ a → p ^ a ≤ m + l → ATGBreakthroughs.Path11.blockLcm n k = ATGBreakthroughs.Path11.blockLcm m l → False := by
  sorry

theorem ATGBreakthroughs.Path13.erdos677_k3_weierstrass_embedding :
    ∀ {n m : ℕ},
      n < m →
        ATGBreakthroughs.Path11.blockLcm n 3 = ATGBreakthroughs.Path11.blockLcm m 3 →
          have t := ↑m + 2 - 2 * (↑n + 2);
          have W := 6 * (↑n + 2) / t + 4;
          have V := 6 / t;
          t ≠ 0 ∧ V ^ 2 = W ^ 3 - 12 * W + 20 := by
  sorry

theorem ATGBreakthroughs.Path13.poly_critical_value_obstruction :
    ∀ {f g A B : Polynomial ℂ},
      2 ≤ f.natDegree →
        2 ≤ g.natDegree →
          1 ≤ A.natDegree →
            1 ≤ B.natDegree →
              f.comp A = g.comp B →
                ∀ (S : Finset ℂ),
                  (∀ c ∈ S, Polynomial.eval c (Polynomial.derivative f) = 0) →
                    (∀ c ∈ S, IsCoprime (g - Polynomial.C (Polynomial.eval c f)) (Polynomial.derivative g)) →
                      ∏ c ∈ S, (A - Polynomial.C c) ∣ Polynomial.derivative B ∧ S.card * g.natDegree < f.natDegree := by
  sorry

end