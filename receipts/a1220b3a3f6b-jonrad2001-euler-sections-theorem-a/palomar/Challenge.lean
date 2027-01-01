module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a1220b3a3f6b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   EulerSections.Place
--   EulerSections.Away
--   EulerSections.CriticalProduct
--   EulerSections.residueSize
--   EulerSections.Moments.g
--   EulerSections.eulerSection
--   EulerSections.testCount
--   EulerSections.finiteEuler
--   EulerSections.taylorSection
--   EulerSections.tc

theorem EulerSections.theorem_A :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
      (S : Finset (EulerSections.Place K)) (b : EulerSections.Away S → ℂ),
      (∀ (i : EulerSections.Away S), ‖b i‖ ≤ 1) →
        ∀ {d : ℕ},
          0 < d →
            (EulerSections.CriticalProduct (EulerSections.residueSize S) b ↔
              ∀ (k : ℕ),
                2 ≤ k →
                  ∀ᶠ (n : ℕ) in Filter.atTop,
                    ∀ (z : ℂ),
                      ‖z‖ ≤ 1 - 1 / ↑k →
                        1 / ↑k ≤ |EulerSections.Moments.g (4 * ↑d + 4) z| →
                          Polynomial.eval z (EulerSections.eulerSection (EulerSections.residueSize S) b ⋯ ⋯ d n) ≠ 0) := by
  sorry

theorem EulerSections.theorem_A_of_approx :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
      (S : Finset (EulerSections.Place K)) (b : EulerSections.Away S → ℂ),
      (∀ (i : EulerSections.Away S), ‖b i‖ ≤ 1) →
        ∀ {d : ℕ},
          0 < d →
            ∀ {q : ℕ → Polynomial ℂ},
              (∀ (n : ℕ), (q n).natDegree ≤ n) →
                (∃ ε,
                    Filter.Tendsto ε Filter.atTop (nhds 0) ∧
                      ∀ (n j : ℕ),
                        j ≤ n →
                          ‖(q n).coeff j - (EulerSections.eulerSection (EulerSections.residueSize S) b ⋯ ⋯ d n).coeff j‖ ≤
                            ε n) →
                  (EulerSections.CriticalProduct (EulerSections.residueSize S) b ↔
                    ∀ (k : ℕ),
                      2 ≤ k →
                        ∀ᶠ (n : ℕ) in Filter.atTop,
                          ∀ (z : ℂ),
                            ‖z‖ ≤ 1 - 1 / ↑k →
                              1 / ↑k ≤ |EulerSections.Moments.g (4 * ↑d + 4) z| → Polynomial.eval z (q n) ≠ 0) := by
  sorry

theorem EulerSections.continuation_iff_sparse_sections :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
      (S : Finset (EulerSections.Place K)) (b : EulerSections.Away S → ℂ),
      (∀ (i : EulerSections.Away S), ‖b i‖ ≤ 1) →
        ∀ {d : ℕ},
          0 < d →
            ((∃ H,
                DifferentiableOn ℂ H {s | 0 < s.re} ∧
                  ∀ (s : ℂ), 1 < s.re → HasProd (fun i => (1 - b i * ↑(EulerSections.residueSize S i) ^ (-s))⁻¹) (H s)) ↔
              ∀ (k : ℕ),
                2 ≤ k →
                  Filter.Tendsto
                    (fun n =>
                      ↑(EulerSections.testCount (4 * ↑d + 4) k
                            (EulerSections.eulerSection (EulerSections.residueSize S) b ⋯ ⋯ d n)) /
                        ↑n)
                    Filter.atTop (nhds 0)) := by
  sorry

theorem EulerSections.continuation_iff_sparse_sections_of_approx :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
      (S : Finset (EulerSections.Place K)) (b : EulerSections.Away S → ℂ),
      (∀ (i : EulerSections.Away S), ‖b i‖ ≤ 1) →
        ∀ {d : ℕ},
          0 < d →
            ∀ {q : ℕ → Polynomial ℂ},
              (∀ (n : ℕ), (q n).natDegree ≤ n) →
                (∃ ε,
                    Filter.Tendsto ε Filter.atTop (nhds 0) ∧
                      ∀ (n j : ℕ),
                        j ≤ n →
                          ‖(q n).coeff j - (EulerSections.eulerSection (EulerSections.residueSize S) b ⋯ ⋯ d n).coeff j‖ ≤
                            ε n) →
                  ((∃ H,
                      DifferentiableOn ℂ H {s | 0 < s.re} ∧
                        ∀ (s : ℂ),
                          1 < s.re → HasProd (fun i => (1 - b i * ↑(EulerSections.residueSize S i) ^ (-s))⁻¹) (H s)) ↔
                    ∀ (k : ℕ),
                      2 ≤ k →
                        Filter.Tendsto (fun n => ↑(EulerSections.testCount (4 * ↑d + 4) k (q n)) / ↑n) Filter.atTop
                          (nhds 0)) := by
  sorry

theorem EulerSections.continuation_iff_tests :
    ∀ {a : ℝ} {F : ℂ → ℂ} {q : ℕ → Polynomial ℂ} {c : ℕ → ℂ},
      1 < a →
        DifferentiableOn ℂ F {s | 1 < s.re} →
          c 0 ≠ 0 →
            (∀ (n : ℕ), (q n).natDegree ≤ n) →
              (∃ ε, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ (n j : ℕ), j ≤ n → ‖(q n).coeff j - c j‖ ≤ ε n) →
                (∃ B K, 1 < B ∧ 0 < K ∧ ∀ (j : ℕ), ‖c j‖ ≤ K * B ^ j) →
                  (∀ᶠ (z : ℂ) in nhds 0, HasSum (fun j => c j * z ^ j) (F (↑a * (1 + z) / (1 - z)))) →
                    ((∃ H,
                        DifferentiableOn ℂ H {s | 0 < s.re} ∧
                          (∀ (s : ℂ), 0 < s.re → H s = 0 → s.re = 1 / 2) ∧ ∀ (s : ℂ), 1 < s.re → H s = F s) ↔
                      ∀ (k : ℕ),
                        2 ≤ k →
                          ∀ᶠ (n : ℕ) in Filter.atTop,
                            ∀ (z : ℂ),
                              ‖z‖ ≤ 1 - 1 / ↑k → 1 / ↑k ≤ |EulerSections.Moments.g a z| → Polynomial.eval z (q n) ≠ 0) := by
  sorry

theorem EulerSections.continuation_iff_sparse :
    ∀ {a : ℝ} {F : ℂ → ℂ} {q : ℕ → Polynomial ℂ} {c : ℕ → ℂ},
      1 < a →
        DifferentiableOn ℂ F {s | 1 < s.re} →
          c 0 ≠ 0 →
            (∀ (n : ℕ), (q n).natDegree ≤ n) →
              (∃ ε, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ (n j : ℕ), j ≤ n → ‖(q n).coeff j - c j‖ ≤ ε n) →
                (∃ B K, 1 < B ∧ 0 < K ∧ ∀ (j : ℕ), ‖c j‖ ≤ K * B ^ j) →
                  (∀ᶠ (z : ℂ) in nhds 0, HasSum (fun j => c j * z ^ j) (F (↑a * (1 + z) / (1 - z)))) →
                    ((∃ H, DifferentiableOn ℂ H {s | 0 < s.re} ∧ ∀ (s : ℂ), 1 < s.re → H s = F s) ↔
                      ∀ (k : ℕ),
                        2 ≤ k → Filter.Tendsto (fun n => ↑(EulerSections.testCount a k (q n)) / ↑n) Filter.atTop (nhds 0)) := by
  sorry

theorem EulerSections.criticalProduct_iff_tests :
    ∀ {ι : Type u_1} {Q : ι → ℕ} {b : ι → ℂ} {d : ℕ} (hQ : ∀ (i : ι), 1 < Q i),
      (∀ (i : ι), ‖b i‖ ≤ 1) →
        ∀ (hw : ∀ (r : ℝ), 1 < r → Summable fun i => ↑(Q i) ^ (-r)),
          0 < d →
            (EulerSections.CriticalProduct Q b ↔
              ∀ (k : ℕ),
                2 ≤ k →
                  ∀ᶠ (n : ℕ) in Filter.atTop,
                    ∀ (z : ℂ),
                      ‖z‖ ≤ 1 - 1 / ↑k →
                        1 / ↑k ≤ |EulerSections.Moments.g (4 * ↑d + 4) z| →
                          Polynomial.eval z (EulerSections.eulerSection Q b hQ ⋯ d n) ≠ 0) := by
  sorry

theorem EulerSections.finite_euler_criterion_of_approx :
    ∀ {ι : Type u_1} {Q : ι → ℕ} {b : ι → ℂ} {d : ℕ} {F : ℂ → ℂ}
      {q : ℕ → Polynomial ℂ},
      0 < d →
        ∀ (hQ : ∀ (i : ι), 1 < Q i),
          (∀ (i : ι), ‖b i‖ ≤ 1) →
            ∀ (hsum : Summable fun i => 1 / ↑(Q i) ^ 2),
              (∀ (s : ℂ), 1 < s.re → HasProd (fun i => (1 - b i * ↑(Q i) ^ (-s))⁻¹) (F s)) →
                DifferentiableOn ℂ F {s | 1 < s.re} →
                  (∀ (n : ℕ), (q n).natDegree ≤ n) →
                    (∃ ε,
                        Filter.Tendsto ε Filter.atTop (nhds 0) ∧
                          ∀ (n j : ℕ),
                            j ≤ n → ‖(q n).coeff j - (EulerSections.eulerSection Q b hQ hsum d n).coeff j‖ ≤ ε n) →
                      ((∃ H,
                          DifferentiableOn ℂ H {s | 0 < s.re} ∧
                            (∀ (s : ℂ), 0 < s.re → H s = 0 → s.re = 1 / 2) ∧ ∀ (s : ℂ), 1 < s.re → H s = F s) ↔
                        ∀ (k : ℕ),
                          2 ≤ k →
                            ∀ᶠ (n : ℕ) in Filter.atTop,
                              ∀ (z : ℂ),
                                ‖z‖ ≤ 1 - 1 / ↑k →
                                  1 / ↑k ≤ |EulerSections.Moments.g (4 * ↑d + 4) z| → Polynomial.eval z (q n) ≠ 0) := by
  sorry

theorem EulerSections.eventually_fixed_test :
    ∀ {κ : Type u_1} {l : Filter κ} {q : κ → Polynomial ℂ} {a ρ c : ℝ},
      1 / 2 < a →
        1 < ρ →
          0 < c →
            Filter.Tendsto (fun n => (q n).natDegree) l Filter.atTop →
              Filter.Tendsto (fun n => ‖(q n).coeff 0‖) l (nhds c) →
                (∀ (R : ℝ), ρ < R → ∃ K, 0 < K ∧ ∀ᶠ (n : κ) in l, ∀ (j : ℕ), ‖(q n).coeff j‖ ≤ K * R ^ j) →
                  Filter.Tendsto (fun n => ‖(q n).leadingCoeff‖ ^ (1 / ↑(q n).natDegree)) l (nhds ρ) →
                    ∃ k,
                      2 ≤ k ∧
                        ∃ δ,
                          0 < δ ∧
                            ∀ᶠ (n : κ) in l,
                              δ ≤ ↑(EulerSections.testCount a k (q n)) / ↑(q n).natDegree ∧
                                ∃ z, Polynomial.eval z (q n) = 0 ∧ ‖z‖ ≤ 1 - 1 / ↑k ∧ 1 / ↑k ≤ |EulerSections.Moments.g a z| := by
  sorry

theorem EulerSections.growth_or_frequent_zeros :
    ∀ {q : ℕ → Polynomial ℂ} {c : ℕ → ℂ} {a : ℝ},
      1 / 2 < a →
        c 0 ≠ 0 →
          (∀ (n : ℕ), (q n).natDegree ≤ n) →
            (∃ ε, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ (n j : ℕ), j ≤ n → ‖(q n).coeff j - c j‖ ≤ ε n) →
              (∃ B K, 1 < B ∧ 0 < K ∧ ∀ (j : ℕ), ‖c j‖ ≤ K * B ^ j) →
                (∀ (R : ℝ), 1 < R → ∃ K, 0 < K ∧ ∀ (j : ℕ), ‖c j‖ ≤ K * R ^ j) ∨
                  ∃ k,
                    2 ≤ k ∧
                      ∃ δ,
                        0 < δ ∧
                          ∃ᶠ (n : ℕ) in Filter.atTop,
                            (q n).natDegree = n ∧
                              δ ≤ ↑(EulerSections.testCount a k (q n)) / ↑n ∧
                                ∃ z, Polynomial.eval z (q n) = 0 ∧ ‖z‖ ≤ 1 - 1 / ↑k ∧ 1 / ↑k ≤ |EulerSections.Moments.g a z| := by
  sorry

theorem EulerSections.bounded_tests_of_growth :
    ∀ {q : ℕ → Polynomial ℂ} {c : ℕ → ℂ} (a : ℝ),
      c 0 ≠ 0 →
        (∀ (n : ℕ), (q n).natDegree ≤ n) →
          (∃ ε, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ (n j : ℕ), j ≤ n → ‖(q n).coeff j - c j‖ ≤ ε n) →
            (∀ (R : ℝ), 1 < R → ∃ K, 0 < K ∧ ∀ (j : ℕ), ‖c j‖ ≤ K * R ^ j) →
              ∀ (k : ℕ), 2 ≤ k → ∃ C, ∀ᶠ (n : ℕ) in Filter.atTop, ↑(EulerSections.testCount a k (q n)) ≤ C := by
  sorry

theorem EulerSections.tests_iff_zeros :
    ∀ {q : ℕ → Polynomial ℂ} {a : ℝ} {F : ℂ → ℂ},
      1 / 2 < a →
        AnalyticOnNhd ℂ F (Metric.ball 0 1) →
          F 0 ≠ 0 →
            TendstoLocallyUniformlyOn (fun n z => Polynomial.eval z (q n)) F Filter.atTop (Metric.ball 0 1) →
              ((∀ (k : ℕ),
                  2 ≤ k →
                    ∀ᶠ (n : ℕ) in Filter.atTop,
                      ∀ (z : ℂ), ‖z‖ ≤ 1 - 1 / ↑k → 1 / ↑k ≤ |EulerSections.Moments.g a z| → Polynomial.eval z (q n) ≠ 0) ↔
                ∀ (z : ℂ), ‖z‖ < 1 → F z = 0 → EulerSections.Moments.g a z = 0) := by
  sorry

theorem EulerSections.finiteEuler_tail :
    ∀ {ι : Type u_1} {Q : ι → ℕ} {b : ι → ℂ} {d : ℕ} {F : ℂ → ℂ},
      0 < d →
        ∀ (hQ : ∀ (i : ι), 1 < Q i),
          (∀ (i : ι), ‖b i‖ ≤ 1) →
            ∀ (hsum : Summable fun i => 1 / ↑(Q i) ^ 2),
              (∀ (s : ℂ), 1 < s.re → HasProd (fun i => (1 - b i * ↑(Q i) ^ (-s))⁻¹) (F s)) →
                ∃ C,
                  0 < C ∧
                    ∀ (n : ℕ) (s : ℂ),
                      2 * ↑d + 2 ≤ s.re → ‖EulerSections.finiteEuler Q b hQ hsum d n s - F s‖ ≤ C * ‖F s‖ * (1 / 4) ^ n := by
  sorry

theorem EulerSections.taylorSection_approx :
    ∀ {f : ℂ → ℂ} {u : ℕ → ℂ → ℂ},
      DifferentiableOn ℂ f (Metric.closedBall 0 (1 / 3)) →
        (∀ (n : ℕ), DifferentiableOn ℂ (u n) (Metric.closedBall 0 (1 / 3))) →
          (∃ C, 0 < C ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 3 → ‖u n z - f z‖ ≤ C * (1 / 4) ^ n) →
            ∃ ε,
              Filter.Tendsto ε Filter.atTop (nhds 0) ∧
                ∀ (n j : ℕ), j ≤ n → ‖(EulerSections.taylorSection n (u n)).coeff j - EulerSections.tc f j‖ ≤ ε n := by
  sorry

theorem EulerSections.euler_exists :
    ∀ {ι : Type u_1} {Q : ι → ℕ} {b : ι → ℂ},
      (∀ (i : ι), 1 < Q i) →
        (∀ (i : ι), ‖b i‖ ≤ 1) →
          (∀ (r : ℝ), 1 < r → Summable fun i => ↑(Q i) ^ (-r)) →
            ∃ F,
              DifferentiableOn ℂ F {s | 1 < s.re} ∧
                (∀ (s : ℂ), 1 < s.re → HasProd (fun i => (1 - b i * ↑(Q i) ^ (-s))⁻¹) (F s)) ∧ ∀ (s : ℂ), 1 < s.re → F s ≠ 0 := by
  sorry

theorem EulerSections.ideal_weights :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : NumberField K]
      (S : Finset (EulerSections.Place K)) (r : ℝ), 1 < r → Summable fun i => ↑(EulerSections.residueSize S i) ^ (-r) := by
  sorry

end