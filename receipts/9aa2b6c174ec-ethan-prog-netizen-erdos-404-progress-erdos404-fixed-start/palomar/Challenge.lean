module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 9aa2b6c174ec; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos404.Foundations.HasFactSumDiv
--   Erdos404.HankelShortProducts.shortProdLen
--   Erdos404.MultiRowLifting.CoversMod
--   Erdos404.Q3TransferAndL2.ruelleIter
--   Erdos404.UnboundedMultiRow.primitiveFourierL1
--   Erdos404.Foundations.UnboundedVal
--   Erdos404.Foundations.HasInfSeqValDiverges
--   Erdos404.Q3TransferAndL2.factCollProb
--   Erdos404.CriticalPrimeTwo.K2Mod
--   Erdos404.MultiRowLifting.ReachableAt
--   Erdos404.MultiRowLifting.risingTerms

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

theorem Erdos404.SuperpolyFixedStart.erdos404_fixed_start_almost_all_first_row :
    ∃ c,
      0 < c ∧
        ∀ (ε : ℝ),
          0 < ε →
            ∃ P₀,
              ∀ p ≥ P₀,
                Nat.Prime p →
                  ∀ (a : ℕ),
                    1 ≤ a →
                      ↑a ≤ (1 - ε) * ↑p →
                        ∃ K,
                          Erdos404.Foundations.HasFactSumDiv p a K ∧
                            Real.exp (c * Real.log ↑p ^ 2 / Real.log (Real.log ↑p)) ≤ ↑K := by
  sorry

theorem Erdos404.SuperpolyFixedStart.erdos404_fixed_start_superpoly :
    ∃ c,
      0 < c ∧
        ∃ P₀,
          ∀ p ≥ P₀,
            Nat.Prime p →
              ∀ (a : ℕ),
                1 ≤ a →
                  2 * a ≤ p →
                    ∃ K,
                      Erdos404.Foundations.HasFactSumDiv p a K ∧
                        Real.exp (c * Real.log ↑p ^ 2 / Real.log (Real.log ↑p)) ≤ ↑K := by
  sorry

theorem Erdos404.SuperpolyFixedStart.erdos404_fixed_start_beats_every_power :
    ∀ (D : ℕ),
      ∃ P₀, ∀ p ≥ P₀, Nat.Prime p → ∀ (a : ℕ), 1 ≤ a → 2 * a ≤ p → Erdos404.Foundations.HasFactSumDiv p a (p ^ D) := by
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

theorem Erdos404.Q3TransferAndL2.ruelleIter_eval_zero :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] {k : ℕ},
      1 ≤ k →
        Erdos404.Q3TransferAndL2.ruelleIter p k 0 =
          1 + ∑ j ∈ Finset.Icc 1 k, Erdos404.UnboundedMultiRow.primitiveFourierL1 p j := by
  sorry

theorem Erdos404.Q3TransferAndL2.ruelle_transfer_lt_two_implies_Q3 :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)],
      (∀ (k : ℕ), 1 ≤ k → Erdos404.Q3TransferAndL2.ruelleIter p k 0 < 2) →
        Erdos404.Foundations.UnboundedVal p 1 ∧ Erdos404.Foundations.HasInfSeqValDiverges p 1 := by
  sorry

theorem Erdos404.Q3TransferAndL2.collision_excess_implies_Q3 :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)],
      (∀ (M : ℕ),
          1 ≤ M →
            ∑ k ∈ Finset.Icc 1 M,
                √(↑((p - 1) * p ^ (k - 1)) *
                    (↑(p ^ k) * Erdos404.Q3TransferAndL2.factCollProb p k -
                      ↑(p ^ (k - 1)) * Erdos404.Q3TransferAndL2.factCollProb p (k - 1))) <
              1) →
        Erdos404.Foundations.UnboundedVal p 1 ∧ Erdos404.Foundations.HasInfSeqValDiverges p 1 := by
  sorry

theorem Erdos404.Q3TransferAndL2.coprime_fixed_horizon_spike_obstruction :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)],
      3 ≤ p →
        ∀ (t : ℕ),
          1 ≤ t →
            ∀ (ε : ℝ),
              0 < ε →
                ∃ K₀,
                  ∀ k ≥ K₀,
                    ∃ η ∈ {η ∈ Finset.Ioo 0 (p ^ k) | ¬p ∣ η},
                      1 - ε < ∏ j ∈ Finset.Ico 2 (p * t), |Real.cos (Real.pi * ↑η * ↑j.factorial / ↑(p ^ k))| := by
  sorry

theorem Erdos404.CriticalPrimeTwo.erdos404_p2_almost_all_finite :
    ∀ (ε : ℚ),
      0 < ε → ∃ Y₀, ∀ Y ≥ Y₀, 1 ≤ Y → ↑{a ∈ Finset.Icc 1 Y | Erdos404.Foundations.UnboundedVal 2 a}.card / ↑Y < ε := by
  sorry

theorem Erdos404.CriticalPrimeTwo.K2_finite_density_tendsto_zero :
    ∀ (ε : ℚ),
      0 < ε → ∃ M₀, ∀ M ≥ M₀, ↑(Erdos404.CriticalPrimeTwo.K2Mod M).card / 2 ^ M < ε := by
  sorry

theorem Erdos404.UnboundedMultiRow.unbounded_multirow_implies_Q3 :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] {a : ℕ},
      a < p →
        Erdos404.MultiRowLifting.ReachableAt p a p →
          ∀ (L : ℕ → ℕ),
            (∀ (r : ℕ), 2 ≤ r → 1 ≤ L r ∧ L r < p ^ (r - 1)) →
              (∀ (r : ℕ),
                  2 ≤ r →
                    have vL := padicValNat p (L r * p - 1).factorial;
                    ∀ (m : ℕ),
                      1 ≤ m →
                        m ≤ p ^ vL →
                          ¬p ∣ m →
                            Erdos404.MultiRowLifting.CoversMod
                              (Erdos404.MultiRowLifting.risingTerms (m * p ^ r - L r * p) (L r * p) (p ^ (r + vL)))
                              (p ^ (r + vL))) →
                (∀ (k : ℕ), 1 ≤ k → Erdos404.MultiRowLifting.ReachableAt p a (k * p)) ∧
                  Erdos404.Foundations.UnboundedVal p a ∧ Erdos404.Foundations.HasInfSeqValDiverges p a := by
  sorry

theorem Erdos404.UnboundedMultiRow.global_fourier_L1_implies_Q3 :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)],
      (∀ (M : ℕ), 1 ≤ M → ∑ k ∈ Finset.Icc 1 M, Erdos404.UnboundedMultiRow.primitiveFourierL1 p k < 1) →
        Erdos404.Foundations.UnboundedVal p 1 ∧ Erdos404.Foundations.HasInfSeqValDiverges p 1 := by
  sorry

theorem Erdos404.Foundations.Kp_empty_interior :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] (x₀ : ℤ) (r : ℕ),
      ∃ a, 1 ≤ a ∧ ↑(p ^ r) ∣ ↑a - x₀ ∧ ¬Erdos404.Foundations.UnboundedVal p a := by
  sorry

theorem Erdos404.MultiRowLifting.p5_complete_first_row_dichotomy :
    Erdos404.Foundations.HasFactSumDiv 5 1 30 ∧
      Erdos404.Foundations.HasFactSumDiv 5 3 30 ∧
        ¬Erdos404.Foundations.HasFactSumDiv 5 2 1 ∧ ¬Erdos404.Foundations.HasFactSumDiv 5 4 1 := by
  sorry

end