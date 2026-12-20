module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 94e311833860; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ATGBreakthroughs.Path14.pellU
--   ATGBreakthroughs.Path14.pellV
--   ATGBreakthroughs.Path14.roughPart
--   ATGBreakthroughs.Path14.smoothPart
--   ATGBreakthroughs.Path14.twoBlockSeq
--   ATGBreakthroughs.Path14.superfact
--   ATGBreakthroughs.Path14.crossBlockResultant
--   ATGBreakthroughs.Path14.blockSmithVec
--   ATGBreakthroughs.Path14.SameIrredFactors
--   ATGBreakthroughs.Path14.blockPolyComp

theorem ATGBreakthroughs.Path14.erdos677_k4_pell_descent_exact :
    ∀ (u v : ℕ),
      1 ≤ u →
        1 ≤ v → ↑v ^ 2 - 3 * ↑u ^ 2 = -2 → ∃ t, u = ATGBreakthroughs.Path14.pellU t ∧ v = ATGBreakthroughs.Path14.pellV t := by
  sorry

theorem ATGBreakthroughs.Path14.erdos677_k4_atg_placed_tensor_width :
    ∀ {n m : ℕ},
      n < m →
        ATGBreakthroughs.Path11.blockLcm n 4 = ATGBreakthroughs.Path11.blockLcm m 4 →
          have u := n ^ 2 + 5 * n + 5;
          have v := m ^ 2 + 5 * m + 5;
          ATGBreakthroughs.Path10.meanWidth {(0, 0), (2, 0), (0, ↑v ^ 2)} ⋯ =
              1 / 2 * (2 + ↑v ^ 2 + √(2 ^ 2 + (↑v ^ 2) ^ 2)) ∧
            (1 + 1 / √2) / 2 * (3 * ↑u ^ 2) ≤ ATGBreakthroughs.Path10.meanWidth {(0, 0), (2, 0), (0, ↑v ^ 2)} ⋯ ∧
              ATGBreakthroughs.Path10.meanWidth {(0, 0), (2, 0), (0, ↑v ^ 2)} ⋯ ≤ 3 * ↑u ^ 2 ∧
                Real.log ↑(3 * u ^ 2) =
                  Real.log ↑(ATGBreakthroughs.radical (3 * u ^ 2)) +
                    ∑ p ∈ (3 * u ^ 2).primeFactors, ↑((3 * u ^ 2).factorization p - 1) * Real.log ↑p := by
  sorry

theorem ATGBreakthroughs.Path14.erdos677_k4_complete_classification :
    ∀ {n m : ℕ},
      n < m → (ATGBreakthroughs.Path11.blockLcm n 4 = ATGBreakthroughs.Path11.blockLcm m 4 ↔ n = 1 ∧ m = 2) := by
  sorry

theorem ATGBreakthroughs.Path14.erdos677_k4_unconditional :
    ∀ {n m : ℕ},
      n + 4 ≤ m → ATGBreakthroughs.Path11.blockLcm n 4 ≠ ATGBreakthroughs.Path11.blockLcm m 4 := by
  sorry

theorem ATGBreakthroughs.Path14.erdos677_rough_smooth_exact_invariance :
    ∀ {n m k : ℕ},
      1 ≤ k →
        n < m →
          ATGBreakthroughs.Path11.blockLcm n k = ATGBreakthroughs.Path11.blockLcm m k →
            ATGBreakthroughs.Path14.roughPart k (ATGBreakthroughs.Path11.blockProd n k) =
                ATGBreakthroughs.Path14.roughPart k (ATGBreakthroughs.Path11.blockProd m k) ∧
              ∃ A B,
                1 ≤ A ∧
                  A < B ∧
                    A.Coprime B ∧
                      A * B ∣ ATGBreakthroughs.Path11.blockLcm 0 k / k ∧
                        A * ATGBreakthroughs.Path14.smoothPart k (ATGBreakthroughs.Path11.blockProd m k) =
                            B * ATGBreakthroughs.Path14.smoothPart k (ATGBreakthroughs.Path11.blockProd n k) ∧
                          Real.log
                                    ↑(ATGBreakthroughs.radical
                                        (ATGBreakthroughs.Path14.smoothPart k (ATGBreakthroughs.Path11.blockProd m k))) +
                                  ∑
                                    p ∈
                                      (ATGBreakthroughs.Path14.smoothPart k
                                          (ATGBreakthroughs.Path11.blockProd m k)).primeFactors,
                                    ↑((ATGBreakthroughs.Path14.smoothPart k
                                                (ATGBreakthroughs.Path11.blockProd m k)).factorization
                                            p -
                                          1) *
                                      Real.log ↑p -
                                (Real.log
                                    ↑(ATGBreakthroughs.radical
                                        (ATGBreakthroughs.Path14.smoothPart k (ATGBreakthroughs.Path11.blockProd n k))) +
                                  ∑
                                    p ∈
                                      (ATGBreakthroughs.Path14.smoothPart k
                                          (ATGBreakthroughs.Path11.blockProd n k)).primeFactors,
                                    ↑((ATGBreakthroughs.Path14.smoothPart k
                                                (ATGBreakthroughs.Path11.blockProd n k)).factorization
                                            p -
                                          1) *
                                      Real.log ↑p) =
                              Real.log ↑B - Real.log ↑A ∧
                            Real.log ↑B - Real.log ↑A < ↑k * Real.log 4 := by
  sorry

theorem ATGBreakthroughs.Path14.erdos677_atg_placed_tensor_smooth_rough_comparison :
    ∀ {n m k : ℕ},
      1 ≤ k →
        n < m →
          ATGBreakthroughs.Path11.blockLcm n k = ATGBreakthroughs.Path11.blockLcm m k →
            have Sn := ATGBreakthroughs.Path14.smoothPart k (ATGBreakthroughs.Path11.blockProd n k);
            have Sm := ATGBreakthroughs.Path14.smoothPart k (ATGBreakthroughs.Path11.blockProd m k);
            Sn < Sm ∧
              ATGBreakthroughs.Path10.meanWidth {(0, 0), (↑Sn, 0), (0, ↑(Sm - Sn))} ⋯ =
                  1 / 2 * (↑Sn + ↑(Sm - Sn) + √(↑Sn ^ 2 + ↑(Sm - Sn) ^ 2)) ∧
                (1 + 1 / √2) / 2 * ↑Sm ≤ ATGBreakthroughs.Path10.meanWidth {(0, 0), (↑Sn, 0), (0, ↑(Sm - Sn))} ⋯ ∧
                  ATGBreakthroughs.Path10.meanWidth {(0, 0), (↑Sn, 0), (0, ↑(Sm - Sn))} ⋯ ≤ ↑Sm := by
  sorry

theorem ATGBreakthroughs.Path14.erdos677_atg_vandermonde_two_block_log_bound :
    ∀ {n m k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l),
      n + k ≤ m →
        let M := k + l - 1;
        have y := fun idx => ATGBreakthroughs.Path14.twoBlockSeq n m k l ⟨↑idx, ⋯⟩;
        ATGBreakthroughs.Path13.vandermondeProd M y =
            ↑(ATGBreakthroughs.Path14.superfact (k - 1)) * ↑(ATGBreakthroughs.Path14.superfact (l - 1)) *
              ATGBreakthroughs.Path14.crossBlockResultant n m k l ∧
          ∑ p ∈ Finset.Icc 1 M with Nat.Prime p, ↑(∑ j ∈ Finset.Icc 1 M, j / p) * Real.log ↑p ≤
              Real.log
                ↑(↑(ATGBreakthroughs.Path14.superfact (k - 1)) * ↑(ATGBreakthroughs.Path14.superfact (l - 1)) *
                    ATGBreakthroughs.Path14.crossBlockResultant n m k l) ∧
            Real.log
                  ↑(↑(ATGBreakthroughs.Path14.superfact (k - 1)) * ↑(ATGBreakthroughs.Path14.superfact (l - 1)) *
                      ATGBreakthroughs.Path14.crossBlockResultant n m k l) ≤
                ↑((M + 1).choose 2) * Real.log ↑(m + l - n - 1) ∧
              (ATGBreakthroughs.Path11.blockLcm n k = ATGBreakthroughs.Path11.blockLcm m l →
                ↑(ATGBreakthroughs.Path11.blockLcm n k) ∣ ATGBreakthroughs.Path14.crossBlockResultant n m k l ∧
                  Real.log ↑(ATGBreakthroughs.Path11.blockLcm n k) ≤
                      Real.log ↑(ATGBreakthroughs.Path14.crossBlockResultant n m k l) ∧
                    Real.log ↑(ATGBreakthroughs.Path14.crossBlockResultant n m k l) ≤ ↑(k * l) * Real.log ↑(m + l - n - 1)) := by
  sorry

theorem ATGBreakthroughs.Path14.erdos677_atg_adelic_matrix_block_comparison :
    ∀ {n m k : ℕ},
      1 ≤ k →
        ∀ (S : Finset ℕ),
          (∀ p ∈ S, Nat.Prime p) →
            ∀ {lam : ℝ},
              0 < lam →
                ∑ p ∈ S, ATGBreakthroughs.Path13.matrixLocalLoss (ATGBreakthroughs.Path14.blockSmithVec n k) p lam ≤
                    lam * Real.log (√↑k * ↑(n + k)) ∧
                  (∀ (p : ℕ),
                      Nat.Prime p →
                        k < p →
                          ATGBreakthroughs.Path13.matrixLocalLoss (ATGBreakthroughs.Path14.blockSmithVec n k) p lam =
                            Real.log
                              (↑k /
                                (↑(k - 1) + ↑p ^ (-(lam * ↑((ATGBreakthroughs.Path11.blockLcm n k).factorization p)))))) ∧
                    (ATGBreakthroughs.Path11.blockLcm n k = ATGBreakthroughs.Path11.blockLcm m k →
                      (∀ (p : ℕ),
                          Nat.Prime p →
                            k < p →
                              ATGBreakthroughs.Path13.matrixLocalLoss (ATGBreakthroughs.Path14.blockSmithVec n k) p lam =
                                ATGBreakthroughs.Path13.matrixLocalLoss (ATGBreakthroughs.Path14.blockSmithVec m k) p lam) ∧
                        ∑ p ∈ S, ATGBreakthroughs.Path13.matrixLocalLoss (ATGBreakthroughs.Path14.blockSmithVec m k) p lam -
                            ∑ p ∈ S,
                              ATGBreakthroughs.Path13.matrixLocalLoss (ATGBreakthroughs.Path14.blockSmithVec n k) p lam =
                          ∑ p ∈ S with p ≤ k,
                            (ATGBreakthroughs.Path13.matrixLocalLoss (ATGBreakthroughs.Path14.blockSmithVec m k) p lam -
                              ATGBreakthroughs.Path13.matrixLocalLoss (ATGBreakthroughs.Path14.blockSmithVec n k) p lam)) := by
  sorry

theorem ATGBreakthroughs.Path14.monic_poly_exact_dth_root_decomp :
    ∀ {d m₀ : ℕ},
      2 ≤ d →
        1 ≤ m₀ →
          ∀ {F : Polynomial ℚ},
            F.Monic →
              F.natDegree = d * m₀ →
                ∃ Q R, Q.Monic ∧ Q.natDegree = m₀ ∧ F = Q ^ d + R ∧ (R = 0 ∨ R.natDegree < (d - 1) * m₀) := by
  sorry

theorem ATGBreakthroughs.Path14.blockPolyQ_dth_root_remainder_ne_zero :
    ∀ {k d : ℕ},
      2 ≤ k → 2 ≤ d → ∀ (Q R : Polynomial ℚ), ATGBreakthroughs.Path11.risingBlockPoly ℚ k = Q ^ d + R → R ≠ 0 := by
  sorry

theorem ATGBreakthroughs.Path14.runge_dth_power_ratio_effective_finite :
    ∀ {k d q p : ℕ},
      2 ≤ k →
        2 ≤ d →
          d ∣ k →
            1 ≤ q →
              q < p →
                {pair |
                    q ^ d * ATGBreakthroughs.Path11.blockProd pair.2 k =
                      p ^ d * ATGBreakthroughs.Path11.blockProd pair.1 k}.Finite := by
  sorry

theorem ATGBreakthroughs.Path14.erdos677_k9_ratio_1_8_no_solutions :
    ∀ (n m : ℕ),
      ATGBreakthroughs.Path11.blockProd m 9 ≠ 8 * ATGBreakthroughs.Path11.blockProd n 9 := by
  sorry

theorem ATGBreakthroughs.Path14.runge_cross_length_even_l2_effective_finite :
    ∀ {s q p : ℕ},
      2 ≤ s →
        1 ≤ q →
          1 ≤ p →
            ¬(s = 2 ∧ q = 2 * p) →
              {pair |
                  q ^ 2 * ATGBreakthroughs.Path11.blockProd pair.2 2 =
                    p ^ 2 * ATGBreakthroughs.Path11.blockProd pair.1 (2 * s)}.Finite := by
  sorry

theorem ATGBreakthroughs.Path14.poly_erdos_woods_degree_sandwich :
    ∀ {K : Type u_1} [inst : Field K] [DecidableEq K]
      [CharZero K] {k l : ℕ},
      2 ≤ k →
        2 ≤ l →
          ∀ {A B : Polynomial K},
            1 ≤ A.natDegree →
              1 ≤ B.natDegree →
                ATGBreakthroughs.Path14.SameIrredFactors (ATGBreakthroughs.Path14.blockPolyComp k A)
                    (ATGBreakthroughs.Path14.blockPolyComp l B) →
                  (k - 1) * A.natDegree + 1 ≤ l * B.natDegree ∧ (l - 1) * B.natDegree + 1 ≤ k * A.natDegree := by
  sorry

theorem ATGBreakthroughs.Path14.poly_erdos_woods_equal_deg_forces_equal_len :
    ∀ {K : Type u_1} [inst : Field K] [DecidableEq K]
      [CharZero K] {k l : ℕ},
      2 ≤ k →
        2 ≤ l →
          ∀ {A B : Polynomial K},
            1 ≤ A.natDegree →
              A.natDegree = B.natDegree →
                ATGBreakthroughs.Path14.SameIrredFactors (ATGBreakthroughs.Path14.blockPolyComp k A)
                    (ATGBreakthroughs.Path14.blockPolyComp l B) →
                  k = l := by
  sorry

theorem ATGBreakthroughs.Path14.poly_erdos_woods_linear_complete_classification :
    ∀ {K : Type u_1} [inst : Field K]
      [DecidableEq K] [CharZero K] {k : ℕ},
      2 ≤ k →
        ∀ {A B : Polynomial K},
          A.natDegree = 1 →
            1 ≤ B.natDegree →
              ATGBreakthroughs.Path14.SameIrredFactors (ATGBreakthroughs.Path14.blockPolyComp k A)
                  (ATGBreakthroughs.Path14.blockPolyComp k B) →
                B = A ∨ B = -A - Polynomial.C ↑(k + 1) := by
  sorry

end