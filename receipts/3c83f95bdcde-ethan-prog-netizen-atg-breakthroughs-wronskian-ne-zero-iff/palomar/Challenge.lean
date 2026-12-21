module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3c83f95bdcde; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ATGBreakthroughs.Path15.wronskian
--   ATGBreakthroughs.Path15.truncRadDeg
--   ATGBreakthroughs.Path15.IsConvexCyclicPolygon
--   ATGBreakthroughs.Path15.cyclicNext
--   ATGBreakthroughs.Path15.regularPolygon
--   ATGBreakthroughs.Path15.kroneckerVec
--   ATGBreakthroughs.Path15.directSumVec
--   ATGBreakthroughs.Path15.normalizedTruncLoss
--   ATGBreakthroughs.Path15.kroneckerFin
--   ATGBreakthroughs.Path15.tensorPowVec
--   ATGBreakthroughs.Path15.tensorPowMat
--   ATGBreakthroughs.Path15.k8Q4

theorem ATGBreakthroughs.Path15.wronskian_ne_zero_iff_linearIndependent :
    ∀ {K : Type u_1} [inst : Field K] [DecidableEq K]
      [CharZero K] {r : ℕ} (g : Fin r → Polynomial K), ATGBreakthroughs.Path15.wronskian g ≠ 0 ↔ LinearIndependent K g := by
  sorry

theorem ATGBreakthroughs.Path15.cartan_vojta_hyperplanes_Pn :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : DecidableEq K]
      [CharZero K] {r q : ℕ},
      2 ≤ r →
        r < q →
          ∀ (H : Fin q → Fin r → K),
            (∀ (σ : Fin r → Fin q), Function.Injective σ → (Matrix.of fun i j => H (σ i) j).det ≠ 0) →
              ∀ (g : Fin r → Polynomial K),
                LinearIndependent K g →
                  (∀ (p : Polynomial K), Irreducible p → ∃ j, ¬p ∣ g j) →
                    have L := fun k => ∑ j, Polynomial.C (H k j) * g j;
                    ((q - r) * Finset.univ.sup fun j => (g j).natDegree) + r * (r - 1) / 2 ≤
                      ∑ k, ATGBreakthroughs.Path15.truncRadDeg (r - 1) (L k) := by
  sorry

theorem ATGBreakthroughs.Path15.brownawell_masser_truncated_abc :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : DecidableEq K]
      [CharZero K] {r : ℕ},
      2 ≤ r →
        ∀ (f : Fin (r + 1) → Polynomial K),
          ∑ j, f j = 0 →
            LinearIndependent K (f ∘ Fin.castSucc) →
              (∀ (p : Polynomial K), Irreducible p → ∃ j, ¬p ∣ f j) →
                (Finset.univ.sup fun j => (f j).natDegree) + r * (r - 1) / 2 ≤
                    ∑ j, ATGBreakthroughs.Path15.truncRadDeg (r - 1) (f j) ∧
                  ∑ j, ATGBreakthroughs.Path15.truncRadDeg (r - 1) (f j) ≤
                    (r - 1) * ∑ j, ATGBreakthroughs.Path10.polyRadDeg (f j) := by
  sorry

theorem ATGBreakthroughs.Path15.polynomial_fermat_waring_Pn :
    ∀ {K : Type u_1} [inst : Field K] [DecidableEq K] [CharZero K]
      {r : ℕ},
      2 ≤ r →
        ∀ (m : Fin (r + 1) → ℕ),
          (∀ (j : Fin (r + 1)), 1 ≤ m j) →
            ∑ j, ↑(r - 1) / ↑(m j) ≤ 1 →
              ∀ (g : Fin (r + 1) → Polynomial K),
                ∑ j, g j ^ m j = 0 →
                  (LinearIndependent K fun j => g j.castSucc ^ m j.castSucc) →
                    (∀ (p : Polynomial K), Irreducible p → ∃ j, ¬p ∣ g j) → False := by
  sorry

theorem ATGBreakthroughs.Path15.polynomial_higher_sUnit_effective_bound :
    ∀ {K : Type u_1} [inst : Field K]
      [inst_1 : DecidableEq K] [CharZero K] {r : ℕ},
      2 ≤ r →
        ∀ (f : Fin (r + 1) → Polynomial K) (S : Polynomial K),
          S ≠ 0 →
            ∑ j, f j = 0 →
              LinearIndependent K (f ∘ Fin.castSucc) →
                (∀ (p : Polynomial K), Irreducible p → ∃ j, ¬p ∣ f j) →
                  (∀ (j : Fin (r + 1)) (p : Polynomial K), Irreducible p → p ∣ f j → p ∣ S) →
                    (Finset.univ.sup fun j => (f j).natDegree) + r * (r - 1) / 2 ≤
                        r * (r - 1) * ATGBreakthroughs.Path10.polyRadDeg S ∧
                      ((∀ (i j : Fin (r + 1)), i ≠ j → IsCoprime (f i) (f j)) →
                        (Finset.univ.sup fun j => (f j).natDegree) + r * (r - 1) / 2 ≤
                          (r - 1) * ATGBreakthroughs.Path10.polyRadDeg S) := by
  sorry

theorem ATGBreakthroughs.Path15.meanWidth_convex_polygon_eq_half_perimeter :
    ∀ {N : ℕ} (hN : 3 ≤ N) (P : Fin N → ℝ × ℝ),
      ATGBreakthroughs.Path15.IsConvexCyclicPolygon P →
        let S := Finset.image P Finset.univ;
        have hS := ⋯;
        ATGBreakthroughs.Path10.meanWidth S hS =
          1 / 2 * ∑ i, ATGBreakthroughs.Path10.ptNorm (P (ATGBreakthroughs.Path15.cyclicNext ⋯ i) - P i) := by
  sorry

theorem ATGBreakthroughs.Path15.meanWidth_regular_polygon_exact :
    ∀ {N : ℕ} (hN : 3 ≤ N) {r : ℝ},
      0 < r →
        let S := Finset.image (ATGBreakthroughs.Path15.regularPolygon N r) Finset.univ;
        have hS := ⋯;
        ATGBreakthroughs.Path15.IsConvexCyclicPolygon (ATGBreakthroughs.Path15.regularPolygon N r) ∧
          ATGBreakthroughs.Path10.meanWidth S hS = ↑N * r * Real.sin (Real.pi / ↑N) := by
  sorry

theorem ATGBreakthroughs.Path15.atg_local_loss_direct_sum_and_kronecker :
    ∀ {q₁ q₂ : ℕ},
      1 ≤ q₁ →
        1 ≤ q₂ →
          ∀ (d₁ : Fin q₁ → ℕ) (d₂ : Fin q₂ → ℕ),
            (∀ (i : Fin q₁), 0 < d₁ i) →
              (∀ (j : Fin q₂), 0 < d₂ j) →
                ∀ {p : ℕ},
                  Nat.Prime p →
                    ∀ (lam : ℝ) (v₁ : Fin q₁ → ℝ) (v₂ : Fin q₂ → ℝ),
                      (∀ (i : Fin q₁), 0 ≤ v₁ i) →
                        (∀ (j : Fin q₂), 0 ≤ v₂ j) →
                          ATGBreakthroughs.Path13.matrixLocalLoss (ATGBreakthroughs.Path15.kroneckerVec d₁ d₂) p lam =
                              ATGBreakthroughs.Path13.matrixLocalLoss d₁ p lam +
                                ATGBreakthroughs.Path13.matrixLocalLoss d₂ p lam ∧
                            ATGBreakthroughs.Path13.matrixLocalLoss (ATGBreakthroughs.Path15.directSumVec d₁ d₂) p lam ≤
                                ↑q₁ / ↑(q₁ + q₂) * ATGBreakthroughs.Path13.matrixLocalLoss d₁ p lam +
                                  ↑q₂ / ↑(q₁ + q₂) * ATGBreakthroughs.Path13.matrixLocalLoss d₂ p lam ∧
                              (∀ (lam₁ lam₂ : ℝ),
                                  0 ≤ lam₁ →
                                    0 ≤ lam₂ →
                                      have vKron := fun k => v₁ (finProdFinEquiv.symm k).1 + v₂ (finProdFinEquiv.symm k).2;
                                      ATGBreakthroughs.Path15.normalizedTruncLoss vKron lam₁ ≤
                                          ATGBreakthroughs.Path15.normalizedTruncLoss v₁ lam₁ +
                                            ATGBreakthroughs.Path15.normalizedTruncLoss v₂ lam₁ ∧
                                        ATGBreakthroughs.Path15.normalizedTruncLoss v₁ lam₁ +
                                            ATGBreakthroughs.Path15.normalizedTruncLoss v₂ lam₂ ≤
                                          ATGBreakthroughs.Path15.normalizedTruncLoss vKron (lam₁ + lam₂)) ∧
                                ∀ (t : ℝ),
                                  0 ≤ t →
                                    t ≤ 1 →
                                      ATGBreakthroughs.Path15.normalizedTruncLoss v₁ lam ≤
                                        t * lam + (1 - t) * ((∑ i, v₁ i) / ↑q₁) := by
  sorry

theorem ATGBreakthroughs.Path15.atg_kronecker_frobenius_and_det_exact :
    ∀ {q₁ q₂ : ℕ} (A : Matrix (Fin q₁) (Fin q₁) ℝ)
      (B : Matrix (Fin q₂) (Fin q₂) ℝ),
      ATGBreakthroughs.Path13.frobeniusNormSq (ATGBreakthroughs.Path15.kroneckerFin A B) =
          ATGBreakthroughs.Path13.frobeniusNormSq A * ATGBreakthroughs.Path13.frobeniusNormSq B ∧
        ATGBreakthroughs.Path13.frobeniusNorm (ATGBreakthroughs.Path15.kroneckerFin A B) =
            ATGBreakthroughs.Path13.frobeniusNorm A * ATGBreakthroughs.Path13.frobeniusNorm B ∧
          (ATGBreakthroughs.Path15.kroneckerFin A B).det = A.det ^ q₂ * B.det ^ q₁ := by
  sorry

theorem ATGBreakthroughs.Path15.atg_tensor_power_adelic_amplification :
    ∀ {q : ℕ},
      1 ≤ q →
        ∀ (d : Fin q → ℕ),
          (∀ (j : Fin q), 0 < d j) →
            ∀ (M : Matrix (Fin q) (Fin q) ℝ),
              ↑(∏ j, d j) ≤ |M.det| →
                ∀ (S : Finset ℕ),
                  (∀ p ∈ S, Nat.Prime p) →
                    ∀ {lam : ℝ},
                      0 < lam →
                        ∀ {m : ℕ},
                          1 ≤ m →
                            (∀ (p : ℕ),
                                Nat.Prime p →
                                  ATGBreakthroughs.Path13.matrixLocalLoss (ATGBreakthroughs.Path15.tensorPowVec d m) p lam =
                                    ↑m * ATGBreakthroughs.Path13.matrixLocalLoss d p lam) ∧
                              ATGBreakthroughs.Path13.frobeniusNorm (ATGBreakthroughs.Path15.tensorPowMat M m) =
                                  ATGBreakthroughs.Path13.frobeniusNorm M ^ m ∧
                                |(ATGBreakthroughs.Path15.tensorPowMat M m).det| = |M.det| ^ (m * q ^ (m - 1)) ∧
                                  ↑(∏ k, ATGBreakthroughs.Path15.tensorPowVec d m k) ≤
                                      |(ATGBreakthroughs.Path15.tensorPowMat M m).det| ∧
                                    ↑m * ∑ p ∈ S, ATGBreakthroughs.Path13.matrixLocalLoss d p lam ≤
                                      ↑m * (lam * Real.log (ATGBreakthroughs.Path13.frobeniusNorm M)) := by
  sorry

theorem ATGBreakthroughs.Path15.blockLcm_zero_ge_two_pow :
    ∀ {k : ℕ}, 7 ≤ k → 2 ^ k ≤ ATGBreakthroughs.Path11.blockLcm 0 k := by
  sorry

theorem ATGBreakthroughs.Path15.blockLcm_zero_lt_three_pow :
    ∀ {k : ℕ}, 1 ≤ k → ATGBreakthroughs.Path11.blockLcm 0 k < 3 ^ k := by
  sorry

theorem ATGBreakthroughs.Path15.erdos677_uniform_three_factor_exclusion :
    ∀ {n m k : ℕ},
      1 ≤ k →
        n < m →
          ATGBreakthroughs.Path11.blockLcm n k = ATGBreakthroughs.Path11.blockLcm m k →
            m + 1 < 3 * (n + k) ∧ (n + k ≤ m → k ^ (k - 1) * (n + 1) ^ k ≤ 3 ^ (2 * k - 2) * (m - n + k - 1) ^ (2 * k - 1)) := by
  sorry

theorem ATGBreakthroughs.Path15.erdos677_k8_exact_diff_of_squares_and_not_square :
    ∀ (n y : ℕ),
      ATGBreakthroughs.Path11.blockProd n 8 + 16 * (2 * n + 9) ^ 2 = ATGBreakthroughs.Path15.k8Q4 n ^ 2 ∧
        ATGBreakthroughs.Path11.blockProd n 4 ≠ y ^ 2 ∧
          ATGBreakthroughs.Path11.blockProd n 6 ≠ y ^ 2 ∧ ATGBreakthroughs.Path11.blockProd n 8 ≠ y ^ 2 := by
  sorry

theorem ATGBreakthroughs.Path15.erdos677_k8_square_ratio_explicit_bound :
    ∀ {q p n m : ℕ},
      1 ≤ q →
        q < p →
          q ^ 2 * ATGBreakthroughs.Path11.blockProd m 8 = p ^ 2 * ATGBreakthroughs.Path11.blockProd n 8 →
            q * (2 * m + 9) < p * (2 * n + 9) ∧
              q * ATGBreakthroughs.Path15.k8Q4 m < p * ATGBreakthroughs.Path15.k8Q4 n ∧
                (p + q) * (2 * n + 9) ^ 2 < 256 * p ^ 2 + 42 * (p + q) ∧ (2 * n + 9) ^ 2 < 256 * p + 42 := by
  sorry

theorem ATGBreakthroughs.Path15.erdos677_k8_four_square_ratios_complete :
    (∀ (n m : ℕ),
        ATGBreakthroughs.Path11.blockProd m 8 ≠ 4 * ATGBreakthroughs.Path11.blockProd n 8) ∧
      (∀ (n m : ℕ), ATGBreakthroughs.Path11.blockProd m 8 = 9 * ATGBreakthroughs.Path11.blockProd n 8 ↔ n = 0 ∧ m = 1) ∧
        (∀ (n m : ℕ), ATGBreakthroughs.Path11.blockProd m 8 ≠ 16 * ATGBreakthroughs.Path11.blockProd n 8) ∧
          ∀ (n m : ℕ), 4 * ATGBreakthroughs.Path11.blockProd m 8 ≠ 9 * ATGBreakthroughs.Path11.blockProd n 8 := by
  sorry

end