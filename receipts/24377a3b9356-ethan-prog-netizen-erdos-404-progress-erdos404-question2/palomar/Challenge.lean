module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 24377a3b9356; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos404.PrimeTwoSpectrum.levelDensity
--   Erdos404.PrimeTwoSpectrum.thresholdDensity
--   Erdos404.OddPrimeSpectralGaps.HasUniversalBlockCover
--   Erdos404.PolylogFrozenUpper.maxFrozenGap
--   Erdos404.SharpHankelGram.risingGramMat
--   Erdos404.SharpHankelGram.shortProdLenSharp
--   Erdos404.PolylogFrozenUpper.PolylogLocalized
--   Erdos404.PolynomialShadowObstructions.factSumPoly
--   Erdos404.PadicContinuity.padicGain
--   Erdos404.ValueDistributionMoments.truncGain

theorem Erdos404.Question2Synthesis.erdos404_question2_master_synthesis :
    ((Erdos404.PrimeTwoSpectrum.levelDensity 2 0 = 1 / 2 ∧
          Erdos404.PrimeTwoSpectrum.levelDensity 2 1 = 0 ∧
            Erdos404.PrimeTwoSpectrum.levelDensity 2 2 = 0 ∧
              Erdos404.PrimeTwoSpectrum.levelDensity 2 3 = 1 / 8 ∧
                Erdos404.PrimeTwoSpectrum.levelDensity 2 4 = 0 ∧
                  Erdos404.PrimeTwoSpectrum.levelDensity 2 5 = 0 ∧
                    Erdos404.PrimeTwoSpectrum.levelDensity 2 6 = 7 / 64 ∧
                      Erdos404.PrimeTwoSpectrum.levelDensity 2 7 = 3 / 128 ∧
                        Erdos404.PrimeTwoSpectrum.levelDensity 2 8 = 1 / 128 ∧
                          Erdos404.PrimeTwoSpectrum.levelDensity 2 9 = 1 / 512 ∧
                            Erdos404.PrimeTwoSpectrum.levelDensity 2 10 = 25 / 1024 ∧
                              Erdos404.PrimeTwoSpectrum.levelDensity 2 11 = 25 / 2048 ∧
                                Erdos404.PrimeTwoSpectrum.levelDensity 2 12 = 7 / 1024 ∧
                                  ∑ k ∈ Finset.range 13, Erdos404.PrimeTwoSpectrum.levelDensity 2 k = 1661 / 2048 ∧
                                    Erdos404.PrimeTwoSpectrum.thresholdDensity 2 13 = 387 / 2048) ∧
        (∀ k ∈ Finset.Icc 6 18,
            0 < Erdos404.PrimeTwoSpectrum.levelDensity 2 k ∧
              ∃ r, ∀ (a : ℕ), a % 2 ^ k = r → Erdos404.FunctionBehavior.ExactGain 2 a k) ∧
          (∀ (k : ℕ),
              1 ≤ k →
                ∀ (a b : ℕ),
                  2 ^ k ∣ ↑a - ↑b →
                    (Erdos404.FunctionBehavior.ExactGain 2 a k ↔ Erdos404.FunctionBehavior.ExactGain 2 b k)) ∧
            (HasSum (fun k => Erdos404.PrimeTwoSpectrum.levelDensity 2 k) 1 ∧
                ∀ (G : ℕ),
                  500000 ≤ Nat.log 2 G →
                    1 - ∑ k ∈ Finset.range G, Erdos404.PrimeTwoSpectrum.levelDensity 2 k ≤ ↑G ^ (-(1 / 5000))) ∧
              ∀ (ε : ℝ),
                0 < ε →
                  ∃ P₀,
                    ∀ p ≥ P₀,
                      Nat.Prime p →
                        ∃ L,
                          HasSum (fun k => Erdos404.PrimeTwoSpectrum.levelDensity p k) L ∧
                            1 / ↑p ≤ L ∧
                              L ≤ ↑p ^ (-1 + ε) ∧
                                ∀ (G : ℕ),
                                  ∑ k ∈ Finset.range G, Erdos404.PrimeTwoSpectrum.levelDensity p k ≤ ↑p ^ (-1 + ε)) ∧
      ((∀ (p k : ℕ),
            p ∈ {3, 5, 7, 11, 13} → k ≤ 5 → ((∀ (a : ℕ), ¬Erdos404.FunctionBehavior.ExactGain p a k) ↔ p = 7 ∧ k = 2)) ∧
          Erdos404.OddPrimeSpectralGaps.HasUniversalBlockCover 7 2 ∧
            Erdos404.OddPrimeSpectralGaps.HasUniversalBlockCover 11 2 ∧
              Erdos404.OddPrimeSpectralGaps.HasUniversalBlockCover 13 2 ∧
                Erdos404.OddPrimeSpectralGaps.HasUniversalBlockCover 17 2 ∧
                  Erdos404.OddPrimeSpectralGaps.HasUniversalBlockCover 19 2 ∧
                    Erdos404.OddPrimeSpectralGaps.HasUniversalBlockCover 23 2) ∧
        ((∀ (p : ℕ),
              Nat.Prime p →
                10 ^ 5 ≤ Real.log ↑p →
                  ∃ d H,
                    2 ≤ d ∧
                      4 ≤ H ∧
                        Real.log ↑p / (13 * Real.log (Real.log ↑p)) ≤ ↑H ∧
                          have T_mid := p ^ (H / 2);
                          have G_p := p ^ (H - 2);
                          have δ_0 := ↑(Erdos404.FunctionBehavior.frozenClasses p).card / ↑p;
                          have δ_cliff :=
                            ∑ k ∈ Finset.Icc 1 H, ↑(Erdos404.FunctionBehavior.levelShadowSet p k).card / ↑(p ^ (k + 1));
                          have δ_deep :=
                            ↑(Finset.filter (Erdos404.SpectralDesert.DeepSpectralDesert p H T_mid)
                                    (Finset.range (p ^ T_mid))).card /
                              ↑(p ^ T_mid);
                          have δ_peak_mid :=
                            ↑(Finset.filter (Erdos404.SpectralDesert.SuperpolyPeak p T_mid)
                                    (Finset.range (p ^ T_mid))).card /
                              ↑(p ^ T_mid);
                          have δ_peak_high :=
                            ↑(Finset.filter (Erdos404.SpectralDesert.SuperpolyPeak p G_p) (Finset.range (p ^ G_p))).card /
                              ↑(p ^ G_p);
                      := by
  sorry

theorem Erdos404.Question2Synthesis.polylog_frozen_average_upper_sharp :
    ∀ {X : ℕ},
      3 * 10 ^ 5 ≤ Real.log ↑X →
        have allP := Finset.filter Nat.Prime (Finset.Icc 2 X);
        (∑ p ∈ allP, ↑(Erdos404.PolylogFrozenUpper.maxFrozenGap p)) / ↑allP.card ≤
          900 * Real.log ↑X ^ 3 * Real.log (Real.log ↑X) := by
  sorry

theorem Erdos404.Question2Synthesis.simultaneous_joint_phase_prescribing_sharp :
    ∀ (P_freeze P_exact P_peak : Finset ℕ),
      (∀ p ∈ P_freeze, Nat.Prime p) →
        (∀ p ∈ P_exact, Nat.Prime p) →
          (∀ p ∈ P_peak, Nat.Prime p) →
            Disjoint P_freeze P_exact →
              Disjoint P_freeze P_peak →
                Disjoint P_exact P_peak →
                  ∀ (k : ℕ → ℕ),
                    (∀ p ∈ P_exact, ∃ a, Erdos404.FunctionBehavior.ExactGain p a (k p)) →
                      (∀ p ∈ P_peak, 10 ^ 5 ≤ Real.log ↑p) →
                        ∃ H,
                          have G := fun p => p ^ (H p - 2);
                          (∀ p ∈ P_peak,
                              4 ≤ H p ∧
                                Real.log ↑p / (13 * Real.log (Real.log ↑p)) ≤ ↑(H p) ∧
                                  Real.exp (1 / 14 * Real.log ↑p ^ 2 / Real.log (Real.log ↑p)) ≤ ↑(G p)) ∧
                            have δ_lb :=
                              ((∏ p ∈ P_freeze, 1 / ↑p) *
                                  ∏ p ∈ P_exact, Erdos404.MultiPrimeJointSpectrum.exactGainDensity p (k p)) *
                                ∏ p ∈ P_peak, (1 - (Real.exp (2 * √(Real.log ↑p * Real.log (Real.log ↑p))) + 1) / ↑p);
                            have δ_phase :=
                              ((∏ p ∈ P_freeze, Erdos404.MultiPrimeJointSpectrum.exactGainDensity p 0) *
                                  ∏ p ∈ P_exact, Erdos404.MultiPrimeJointSpectrum.exactGainDensity p (k p)) *
                                ∏ p ∈ P_peak, Erdos404.MultiPrimeJointSpectrum.tailDensity p (G p);
                            0 < δ_lb ∧
                              δ_lb ≤ δ_phase ∧
                                Filter.Tendsto
                                    (fun Y =>
                                      ↑{a ∈ Finset.Icc 1 Y |
                                              (∀ p ∈ P_freeze, Erdos404.FunctionBehavior.ExactGain p a 0) ∧
                                                (∀ p ∈ P_exact, Erdos404.FunctionBehavior.ExactGain p a (k p)) ∧
                                                  ∀ p ∈ P_peak,
                                                    Erdos404.Foundations.HasFactSumDiv p a
                                                      (padicValNat p a.factorial + G p)}.card /
                                        ↑Y)
                                    Filter.atTop (nhds δ_phase) ∧
                                  ∃ Q a₀,
                                    0 < Q ∧
                                      1 ≤ a₀ ∧
                                        ∀ (t : ℕ),
                                          have a := a₀ + t * Q;
                                          (∀ p ∈ P_freeze, Erdos404.FunctionBehavior.ExactGain p a 0) ∧
                                            (∀ p ∈ P_exact, Erdos404.FunctionBehavior.ExactGain p a (k p)) ∧
                                              ∀ p ∈ P_peak,
                                                Erdos404.SpectralDesert.superpolyFloorSet p (H p) (G p) a ∧
                                                  Erdos404.Foundations.HasFactSumDiv p a (padicValNat p a.factorial + G p) := by
  sorry

theorem Erdos404.Question2Synthesis.prime_power_asymmetric_cliff_superpoly_sharp :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)],
      10 ^ 5 ≤ Real.log ↑p →
        ∃ H,
          2 ≤ H ∧
            Real.log ↑p / (13 * Real.log (Real.log ↑p)) ≤ ↑H ∧
              Real.exp (1 / 14 * Real.log ↑p ^ 2 / Real.log (Real.log ↑p)) ≤ ↑(p ^ H) ∧
                have N := p ^ (H + 1);
                Erdos404.FunctionBehavior.ExactGain p (N - 3) 0 ∧
                  Erdos404.Foundations.HasFactSumDiv p (N - 2) (padicValNat p (N - 2).factorial + p ^ H) ∧
                    Erdos404.FunctionBehavior.ExactGain p (N - 1) 0 ∧
                      Erdos404.Foundations.HasFactSumDiv p N (padicValNat p N.factorial + p ^ H) := by
  sorry

theorem Erdos404.SharpHankelGram.det_hankelMat_eq_det_risingGramMat :
    ∀ (r : ℕ → ℤ) (t m : ℕ),
      (Erdos404.HankelShortProducts.hankelMat r t m).det = (Erdos404.SharpHankelGram.risingGramMat r t m).det := by
  sorry

theorem Erdos404.SharpHankelGram.shortProdLenSharp_subpoly_bound :
    ∀ {q : ℕ},
      10 ^ 5 ≤ Real.log ↑q →
        ∃ d,
          2 ≤ d ∧ ↑(Erdos404.SharpHankelGram.shortProdLenSharp q d) ≤ Real.exp (2 * √(Real.log ↑q * Real.log (Real.log ↑q))) := by
  sorry

theorem Erdos404.PolylogFrozenUpper.polylog_frozen_density_one_two_sided :
    ∀ (ε : ℝ),
      0 < ε →
        ∃ X₀,
          ∀ X ≥ X₀,
            have allP := Finset.filter Nat.Prime (Finset.Icc 2 X);
            ↑{p ∈ allP | ¬Erdos404.PolylogFrozenUpper.PolylogLocalized p}.card / ↑allP.card < ε := by
  sorry

theorem Erdos404.SharpSuperpolyRegime.erdos404_q2_bimodal_phase_separation_sharp :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)],
      10 ^ 5 ≤ Real.log ↑p →
        ∃ d H,
          2 ≤ d ∧
            4 ≤ H ∧
              Real.log ↑p / (13 * Real.log (Real.log ↑p)) ≤ ↑H ∧
                ↑(Erdos404.SharpHankelGram.shortProdLenSharp (p ^ H) d) ≤ Real.exp (9 * Real.log ↑p / 10) ∧
                  have T_mid := p ^ (H / 2);
                  have G_p := p ^ (H - 2);
                  have δ_0 := ↑(Erdos404.FunctionBehavior.frozenClasses p).card / ↑p;
                  have δ_cliff :=
                    ∑ k ∈ Finset.Icc 1 H, ↑(Erdos404.FunctionBehavior.levelShadowSet p k).card / ↑(p ^ (k + 1));
                  have δ_deep :=
                    ↑(Finset.filter (Erdos404.SpectralDesert.DeepSpectralDesert p H T_mid)
                            (Finset.range (p ^ T_mid))).card /
                      ↑(p ^ T_mid);
                  have δ_peak_mid :=
                    ↑(Finset.filter (Erdos404.SpectralDesert.SuperpolyPeak p T_mid) (Finset.range (p ^ T_mid))).card /
                      ↑(p ^ T_mid);
                  have δ_peak_high :=
                    ↑(Finset.filter (Erdos404.SpectralDesert.SuperpolyPeak p G_p) (Finset.range (p ^ G_p))).card /
                      ↑(p ^ G_p);
                  have δ_out :=
                    ↑(Finset.filter
                            (Erdos404.SpectralDesert.LowGainOutsideStrip p
                              (Erdos404.SharpHankelGram.shortProdLenSharp (p ^ H) d) T_mid)
                            (Finset.range (p ^ T_mid))).card /
                      ↑(p ^ T_mid);
                  Real.exp (1 / 27 * Real.log ↑p ^ 2 / Real.log (Real.log ↑p)) ≤ ↑T_mid ∧
                    Real.exp (1 / 14 * Real.log ↑p ^ 2 / Real.log (Real.log ↑p)) ≤ ↑G_p ∧
                      Filter.Tendsto (fun Y => ↑{a ∈ Finset.Icc 1 Y | Erdos404.FunctionBehavior.ExactGain p a 0}.card / ↑Y)
                          Filter.atTop (nhds δ_0) ∧
                        Filter.Tendsto
                            (fun Y =>
                              ↑(Finset.filter (Erdos404.SpectralDesert.LevelZeroCliffSet p H) (Finset.Icc 1 Y)).card / ↑Y)
                            Filter.atTop (nhds δ_cliff) ∧
                          Filter.Tendsto
                              (fun Y =>
                                ↑(Finset.filter (Erdos404.SpectralDesert.DeepSpectralDesert p H T_mid)
                                        (Finset.Icc 1 Y)).card /
                                  ↑Y)
                              Filter.atTop (nhds δ_deep) ∧
                            Filter.Tendsto
                                (fun Y =>
                                  ↑(Finset.filter (Erdos404.SpectralDesert.SuperpolyPeak p T_mid) (Finset.Icc 1 Y)).card /
                                    ↑Y)
                                Filter.atTop (nhds δ_peak_mid) ∧
                              Filter.Tendsto
                                  (fun Y =>
                                    ↑(Finset.filter (Erdos404.SpectralDesert.SuperpolyPeak p G_p) (Finset.Icc 1 Y)).card /
                                      ↑Y)
                                  Filter.atTop (nhds δ_peak_high) ∧
                                δ_0 + δ_cliff + δ_deep + δ_peak_mid = 1 ∧
                                  2 / ↑p ≤ δ_0 ∧
                                    δ_0 ≤ Real.exp (2 * √(Real.log ↑p * Real.log (Real.log ↑p))) / ↑p ∧
                                      δ_cliff ≤
                                          (Real.exp (2 * √(2 * Real.log ↑p * Real.log (2 * Real.log ↑p))) + 2) / ↑(p ^ 2) ∧
                                        δ_deep ≤ Real.exp (-(1 / 27 * Real.log ↑p ^ 2 / Real.log (Real.log ↑p))) ∧
                                          1 - (Real.exp (2 * √(Real.log ↑p * Real.log (Real.log ↑p))) + 1) / ↑p ≤
                                              δ_peak_high ∧
                                            δ_peak_high ≤ δ_peak_mid ∧
                                              Filter.Tendsto
                                                  (fun Y =>
                                                    ↑(Finset.filter
                                                            (Erdos404.SpectralDesert.LowGainOutsideStrip p
                                                              := by
  sorry

theorem Erdos404.OddPrimeSpectralGaps.unique_odd_prime_spectral_gap_small :
    ∀ {p k : ℕ},
      p ∈ {3, 5, 7, 11, 13} → k ≤ 5 → ((∀ (a : ℕ), ¬Erdos404.FunctionBehavior.ExactGain p a k) ↔ p = 7 ∧ k = 2) := by
  sorry

theorem Erdos404.PrimeTwoSpectrum.p2_exact_level_densities_0_to_12 :
    Erdos404.PrimeTwoSpectrum.levelDensity 2 0 = 1 / 2 ∧
      Erdos404.PrimeTwoSpectrum.levelDensity 2 1 = 0 ∧
        Erdos404.PrimeTwoSpectrum.levelDensity 2 2 = 0 ∧
          Erdos404.PrimeTwoSpectrum.levelDensity 2 3 = 1 / 8 ∧
            Erdos404.PrimeTwoSpectrum.levelDensity 2 4 = 0 ∧
              Erdos404.PrimeTwoSpectrum.levelDensity 2 5 = 0 ∧
                Erdos404.PrimeTwoSpectrum.levelDensity 2 6 = 7 / 64 ∧
                  Erdos404.PrimeTwoSpectrum.levelDensity 2 7 = 3 / 128 ∧
                    Erdos404.PrimeTwoSpectrum.levelDensity 2 8 = 1 / 128 ∧
                      Erdos404.PrimeTwoSpectrum.levelDensity 2 9 = 1 / 512 ∧
                        Erdos404.PrimeTwoSpectrum.levelDensity 2 10 = 25 / 1024 ∧
                          Erdos404.PrimeTwoSpectrum.levelDensity 2 11 = 25 / 2048 ∧
                            Erdos404.PrimeTwoSpectrum.levelDensity 2 12 = 7 / 1024 ∧
                              ∑ k ∈ Finset.range 13, Erdos404.PrimeTwoSpectrum.levelDensity 2 k = 1661 / 2048 ∧
                                Erdos404.PrimeTwoSpectrum.thresholdDensity 2 13 = 387 / 2048 := by
  sorry

theorem Erdos404.PrimeTwoSpectrum.p2_threshold_period_halving :
    ∀ {M : ℕ},
      2 ≤ M →
        ∀ {a b : ℕ},
          2 ^ (M - 1) ∣ ↑a - ↑b →
            (Erdos404.Foundations.HasFactSumDiv 2 a (padicValNat 2 a.factorial + M) ↔
              Erdos404.Foundations.HasFactSumDiv 2 b (padicValNat 2 b.factorial + M)) := by
  sorry

theorem Erdos404.PolynomialShadowObstructions.linear_power_obstruction_int :
    ∀ {S : Finset ℕ},
      (∀ i ∈ S, 1 ≤ i) →
        (∀ (m : ℤ), m ≠ 2 → ¬Polynomial.X + Polynomial.C m ∣ Erdos404.PolynomialShadowObstructions.factSumPoly ℤ S) ∧
          (Polynomial.X + Polynomial.C 2 ∣ Erdos404.PolynomialShadowObstructions.factSumPoly ℤ S ↔ 1 ∈ S) ∧
            ((Polynomial.X + Polynomial.C 2) ^ 2 ∣ Erdos404.PolynomialShadowObstructions.factSumPoly ℤ S ↔
                S = {1, 2} ∨ S = {1, 3}) ∧
              ((Polynomial.X + Polynomial.C 2) ^ 3 ∣ Erdos404.PolynomialShadowObstructions.factSumPoly ℤ S ↔ S = {1, 3}) ∧
                ¬(Polynomial.X + Polynomial.C 2) ^ 4 ∣ Erdos404.PolynomialShadowObstructions.factSumPoly ℤ S := by
  sorry

theorem Erdos404.PolynomialShadowObstructions.quadratic_irrational_padic_shadows :
    ∀ (p : ℕ) [hp : Fact (Nat.Prime p)],
      p % 5 = 1 ∨ p % 5 = 4 →
        ∃ α₁ α₂,
          α₁ ≠ α₂ ∧
            ∀ (α : ℤ_[p]),
              α = α₁ ∨ α = α₂ →
                α ^ 2 + 5 * α + 5 = 0 ∧
                  (∀ (z : ℤ), ↑z ≠ α) ∧
                    (∀ (r a : ℕ),
                        ↑p ^ r ∣ ↑a - α →
                          p ^ (padicValNat p a.factorial + 2 * r) ∣ a.factorial + (a + 4).factorial ∧
                            Erdos404.Foundations.HasFactSumDiv p a (padicValNat p a.factorial + 2 * r)) ∧
                      ∀ (r : ℕ),
                        ∃ a, ↑p ^ r ∣ ↑a - α ∧ Erdos404.Foundations.HasFactSumDiv p a (padicValNat p a.factorial + 2 * r) := by
  sorry

theorem Erdos404.RecordGrowthFamilies.finite_record_growth_exact_log_subseq :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] {r : ℕ},
      1 ≤ r →
        ∃ a k,
          3 * r ≤ k ∧
            p ^ k ≤ a ∧
              a < p ^ (k + 1) ∧
                Nat.log p a = k ∧
                  a < p * (p ^ r + 2).factorial ∧
                    Erdos404.FunctionBehavior.ExactGain p a k ∧ ¬Erdos404.Foundations.UnboundedVal p a := by
  sorry

theorem Erdos404.PadicContinuity.padicGain_continuous :
    ∀ (p : ℕ) [hp : Fact (Nat.Prime p)],
      Continuous (Erdos404.PadicContinuity.padicGain p) := by
  sorry

theorem Erdos404.ValueDistributionMoments.multiprime_truncGain_zero_covariance :
    ∀ {p q : ℕ},
      Nat.Prime p →
        Nat.Prime q →
          p ≠ q →
            ∀ (Mp Mq : ℕ),
              Filter.Tendsto
                (fun Y =>
                  have μp := (∑ a ∈ Finset.Icc 1 Y, ↑(Erdos404.ValueDistributionMoments.truncGain p Mp a)) / ↑Y;
                  have μq := (∑ a ∈ Finset.Icc 1 Y, ↑(Erdos404.ValueDistributionMoments.truncGain q Mq a)) / ↑Y;
                  (∑ a ∈ Finset.Icc 1 Y,
                      (↑(Erdos404.ValueDistributionMoments.truncGain p Mp a) - μp) *
                        (↑(Erdos404.ValueDistributionMoments.truncGain q Mq a) - μq)) /
                    ↑Y)
                Filter.atTop (nhds 0) := by
  sorry

end