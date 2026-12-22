module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a94844561f01; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos404.OddPrimePositiveMeasure.KpMod
--   Erdos404.Foundations.HasFactSumDiv
--   Erdos404.OddPrimeTailEngine.UniformRowWords
--   Erdos404.OddPrimeTailEngine.ITail
--   Erdos404.CriticalPrimeTwo.K2Mod
--   Erdos404.Foundations.UnboundedVal
--   Erdos404.Q3TransferAndL2.factCollCount
--   Erdos404.Foundations.HasInfSeqValDiverges
--   Erdos404.Q3TransferAndL2.ruelleIter
--   Erdos404.HankelShortProducts.shortProdLen

theorem Erdos404.OddPrimePositiveMeasure.erdos404_two_sided_phase_transition :
    (∀ (M : ℕ),
        1025 ≤ Nat.log 2 M →
          ↑(Erdos404.OddPrimePositiveMeasure.KpMod 2 M).card / 2 ^ M ≤
            26368 * ↑(Nat.log 2 (Nat.log 2 M)) / ↑(Nat.log 2 M)) ∧
      ∀ (ε : ℝ),
        0 < ε →
          ∃ P₀,
            ∀ p ≥ P₀,
              Nat.Prime p →
                ∀ (M : ℕ),
                  1 ≤ M →
                    1 - ↑p ^ (-1 + ε) ≤ ↑(Erdos404.OddPrimePositiveMeasure.KpMod p M).card / ↑p ^ M ∧
                      ↑(Erdos404.OddPrimePositiveMeasure.KpMod p M).card / ↑p ^ M ≤ 1 - 1 / ↑p := by
  sorry

theorem Erdos404.OddPrimePositiveMeasure.erdos404_odd_prime_superpoly_integer_density :
    ∀ {ε : ℝ},
      0 < ε →
        ∃ c,
          0 < c ∧
            ∃ P₀,
              ∀ p ≥ P₀,
                Nat.Prime p →
                  ∃ Ap,
                    Real.exp (c * Real.log ↑p ^ 2 / Real.log (Real.log ↑p)) ≤ ↑Ap ∧
                      ∃ Y₀,
                        ∀ Y ≥ Y₀,
                          1 ≤ Y →
                            1 - ↑p ^ (-1 + ε) ≤
                              ↑{a ∈ Finset.Icc 1 Y |
                                      Erdos404.Foundations.HasFactSumDiv p a
                                        (padicValNat p a.factorial + Ap * Nat.log p Y)}.card /
                                ↑Y := by
  sorry

theorem Erdos404.OddPrimePositiveMeasure.KpMod_density_lower_bound_explicit :
    ∀ {ε : ℝ},
      0 < ε →
        ∃ P₀,
          ∀ p ≥ P₀,
            Nat.Prime p →
              ∀ (M : ℕ),
                1 ≤ M →
                  1 - ↑p ^ (-1 + ε) ≤ ↑(Erdos404.OddPrimePositiveMeasure.KpMod p M).card / ↑p ^ M ∧
                    ↑(Erdos404.OddPrimePositiveMeasure.KpMod p M).card / ↑p ^ M ≤ 1 - 1 / ↑p := by
  sorry

theorem Erdos404.OddPrimeTailEngine.I_tail_bound :
    ∀ {p H : ℕ} [hp : Fact (Nat.Prime p)]
      (U : Erdos404.OddPrimeTailEngine.UniformRowWords p H) {k B : ℕ},
      1 ≤ k →
        1 ≤ B →
          Erdos404.OddPrimeTailEngine.ITail U k B ≤
            ↑p ^ (-↑k + 8 * ↑k / ↑p ^ H + (16 * ↑B + 16) + (5 * ↑B + 2 * (↑(Nat.log 2 k) + 1)) * ↑(Nat.log 2 k)) := by
  sorry

theorem Erdos404.QuantitativeCriticalPrimeTwo.K2Mod_density_explicit_dyadic :
    ∀ {r₂ M : ℕ},
      4 ≤ r₂ → 2 ^ (2 ^ (r₂ + 6) + 1) ≤ M → ↑(Erdos404.CriticalPrimeTwo.K2Mod M).card / 2 ^ M ≤ 103 * ↑r₂ / 2 ^ r₂ := by
  sorry

theorem Erdos404.QuantitativeCriticalPrimeTwo.K2Mod_density_explicit_log :
    ∀ {M : ℕ},
      1025 ≤ Nat.log 2 M →
        ↑(Erdos404.CriticalPrimeTwo.K2Mod M).card / 2 ^ M ≤ 26368 * ↑(Nat.log 2 (Nat.log 2 M)) / ↑(Nat.log 2 M) := by
  sorry

theorem Erdos404.QuantitativeCriticalPrimeTwo.erdos404_p2_quantitative_finite_gain_density :
    ∀ {Y : ℕ},
      1026 ≤ Nat.log 2 (Nat.log 2 Y) →
        have M := Nat.log 2 Y / 2;
        ↑{a ∈ Finset.Icc 1 Y | Erdos404.Foundations.HasFactSumDiv 2 a (padicValNat 2 a.factorial + M)}.card / ↑Y ≤
          53000 * ↑(Nat.log 2 (Nat.log 2 (Nat.log 2 Y))) / ↑(Nat.log 2 (Nat.log 2 Y)) := by
  sorry

theorem Erdos404.QuantitativeCriticalPrimeTwo.erdos404_p2_quantitative_infinite_density :
    ∀ {Y : ℕ},
      1026 ≤ Nat.log 2 (Nat.log 2 Y) →
        ↑{a ∈ Finset.Icc 1 Y | Erdos404.Foundations.UnboundedVal 2 a}.card / ↑Y ≤
          53000 * ↑(Nat.log 2 (Nat.log 2 (Nat.log 2 Y))) / ↑(Nat.log 2 (Nat.log 2 Y)) := by
  sorry

theorem Erdos404.Q3TransferAndL2.steinhaus_L2_split_implies_Q3 :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] (U : ℕ → Bool),
      (∀ (M : ℕ),
          1 ≤ M →
            have IU := {j ∈ Finset.Ico 2 (p * M) | U j = true};
            p ^ M * Erdos404.Q3TransferAndL2.factCollCount IU (p ^ M) < 2 * 4 ^ IU.card) →
        (∀ (M : ℕ),
            1 ≤ M →
              have IV := {j ∈ Finset.Ico 2 (p * M) | U j = false};
              p ^ M * Erdos404.Q3TransferAndL2.factCollCount IV (p ^ M) < 2 * 4 ^ IV.card) →
          Erdos404.Foundations.UnboundedVal p 1 ∧ Erdos404.Foundations.HasInfSeqValDiverges p 1 := by
  sorry

theorem Erdos404.Q3TransferAndL2.exists_start_Q3_iff_nonzero_padic_zero_sum :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)],
      (∃ a, 1 ≤ a ∧ Erdos404.Foundations.UnboundedVal p a) ↔
        ∃ e,
          (∃ n, 1 ≤ n ∧ e n = true) ∧ ∀ (M : ℕ), ∃ N, ∀ N' ≥ N, p ^ M ∣ ∑ n ∈ Finset.Icc 1 N' with e n = true, n.factorial := by
  sorry

theorem Erdos404.Q3TransferAndL2.ruelle_transfer_lt_two_implies_Q3 :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)],
      (∀ (k : ℕ), 1 ≤ k → Erdos404.Q3TransferAndL2.ruelleIter p k 0 < 2) →
        Erdos404.Foundations.UnboundedVal p 1 ∧ Erdos404.Foundations.HasInfSeqValDiverges p 1 := by
  sorry

theorem Erdos404.SuperpolyFixedStart.erdos404_fixed_start_power_saving_first_row :
    ∃ c,
      0 < c ∧
        ∃ P₀,
          ∀ p ≥ P₀,
            Nat.Prime p →
              ∀ (a : ℕ),
                1 ≤ a →
                  ↑a + ↑p ^ (9 / 10) + 1 ≤ ↑p →
                    ∃ K,
                      Erdos404.Foundations.HasFactSumDiv p a K ∧
                        Real.exp (c * Real.log ↑p ^ 2 / Real.log (Real.log ↑p)) ≤ ↑K := by
  sorry

theorem Erdos404.SuperpolyFixedStart.erdos404_p2_almost_all_sub_omega :
    ∀ (ω : ℕ → ℕ),
      (∀ (M : ℕ), ∃ N₀, ∀ n ≥ N₀, M ≤ ω n) →
        ∀ (ε : ℚ),
          0 < ε →
            ∃ Y₀,
              ∀ Y ≥ Y₀,
                1 ≤ Y →
                  ↑{a ∈ Finset.Icc 1 Y | Erdos404.Foundations.HasFactSumDiv 2 a (padicValNat 2 a.factorial + ω a)}.card /
                      ↑Y <
                    ε := by
  sorry

theorem Erdos404.HankelShortProducts.short_rising_prod_covers_mod :
    ∀ {q d : ℕ},
      3 ≤ q →
        2 ≤ d →
          ∀ (b : ℤ) (L : List ℕ),
            Erdos404.HankelShortProducts.shortProdLen q d ≤ L.length →
              (∀ (i : Fin L.length), L[i].Coprime q) →
                (∀ (j : ℕ) (hj : j + 1 < L.length), ↑q ∣ ↑L[j + 1] - (b + ↑j) * ↑L[j]) →
                  Erdos404.MultiRowLifting.CoversMod L q := by
  sorry

theorem Erdos404.CriticalPrimeTwo.erdos404_p2_almost_all_finite :
    ∀ (ε : ℚ),
      0 < ε → ∃ Y₀, ∀ Y ≥ Y₀, 1 ≤ Y → ↑{a ∈ Finset.Icc 1 Y | Erdos404.Foundations.UnboundedVal 2 a}.card / ↑Y < ε := by
  sorry

theorem Erdos404.Foundations.Kp_empty_interior :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] (x₀ : ℤ) (r : ℕ),
      ∃ a, 1 ≤ a ∧ ↑(p ^ r) ∣ ↑a - x₀ ∧ ¬Erdos404.Foundations.UnboundedVal p a := by
  sorry

end