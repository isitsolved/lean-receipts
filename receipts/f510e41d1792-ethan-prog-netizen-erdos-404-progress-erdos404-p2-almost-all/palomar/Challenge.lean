module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt f510e41d1792; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos404.Foundations.UnboundedVal
--   Erdos404.CriticalPrimeTwo.K2Mod
--   Erdos404.CriticalPrimeTwo.trunc2
--   Erdos404.CriticalPrimeTwo.SolvesK2
--   Erdos404.CriticalPrimeTwo.InMode
--   Erdos404.CriticalPrimeTwo.maskSet
--   Erdos404.CriticalPrimeTwo.ReducedPoly
--   Erdos404.CriticalPrimeTwo.cyl
--   Erdos404.CriticalPrimeTwo.DoubleRootAt
--   Erdos404.CriticalPrimeTwo.HPolyS
--   Erdos404.CriticalPrimeTwo.RPolyS
--   Erdos404.CriticalPrimeTwo.DPolyS
--   Erdos404.Foundations.risingProdNat
--   Erdos404.CriticalPrimeTwo.s2
--   Erdos404.MultiRowLifting.ReachableAt
--   Erdos404.MultiRowLifting.CoversMod
--   Erdos404.MultiRowLifting.risingTerms
--   Erdos404.Foundations.HasInfSeqValDiverges
--   Erdos404.UnboundedMultiRow.primitiveFourierL1
--   Erdos404.Foundations.HasFactSumDiv

theorem Erdos404.CriticalPrimeTwo.erdos404_p2_almost_all_finite :
    ∀ (ε : ℚ),
      0 < ε → ∃ Y₀, ∀ Y ≥ Y₀, 1 ≤ Y → ↑{a ∈ Finset.Icc 1 Y | Erdos404.Foundations.UnboundedVal 2 a}.card / ↑Y < ε := by
  sorry

theorem Erdos404.CriticalPrimeTwo.erdos404_p2_finite_subset_density :
    ∀ (ε : ℚ),
      0 < ε →
        ∃ Y₀,
          ∀ Y ≥ Y₀,
            1 ≤ Y → ∀ (S : Finset ℕ), (∀ a ∈ S, 1 ≤ a ∧ a ≤ Y ∧ Erdos404.Foundations.UnboundedVal 2 a) → ↑S.card / ↑Y < ε := by
  sorry

theorem Erdos404.CriticalPrimeTwo.K2_finite_density_tendsto_zero :
    ∀ (ε : ℚ),
      0 < ε → ∃ M₀, ∀ M ≥ M₀, ↑(Erdos404.CriticalPrimeTwo.K2Mod M).card / 2 ^ M < ε := by
  sorry

theorem Erdos404.CriticalPrimeTwo.unified_simple_branch_cover :
    ∀ (mode : Fin 4) {v : ℕ},
      1 ≤ v →
        ∀ (d : ℕ) {ε : ℚ},
          0 < ε →
            ∃ F,
              ∑ c ∈ F, 1 / 2 ^ c.1 < ε ∧
                ∀ (x : ℕ → Bool),
                  Erdos404.CriticalPrimeTwo.trunc2 x (v + 1) = 2 ^ v - 2 →
                    (∃ e,
                        Erdos404.CriticalPrimeTwo.SolvesK2 x e ∧
                          (∀ (N : ℕ),
                              7 ≤ N → Erdos404.CriticalPrimeTwo.InMode mode (Erdos404.CriticalPrimeTwo.maskSet e N)) ∧
                            ∀ (N M : ℕ),
                              2 * d + 10 ≤ N →
                                d + 2 ≤ M →
                                  ¬2 ^ (d + 1) ∣
                                      Polynomial.eval (↑(Erdos404.CriticalPrimeTwo.trunc2 x M / 2))
                                        (Polynomial.derivative
                                          (Erdos404.CriticalPrimeTwo.ReducedPoly mode
                                            (Erdos404.CriticalPrimeTwo.maskSet e N)))) →
                      ∃ c ∈ F, x ∈ Erdos404.CriticalPrimeTwo.cyl c.1 c.2 := by
  sorry

theorem Erdos404.CriticalPrimeTwo.double_root_branch_cover :
    ∀ {v : ℕ},
      1 ≤ v →
        ∀ {ε : ℚ},
          0 < ε →
            ∃ F,
              ∑ c ∈ F, 1 / 2 ^ c.1 < ε ∧
                ∀ (x : ℕ → Bool),
                  Erdos404.CriticalPrimeTwo.trunc2 x (v + 1) = 2 ^ v - 2 →
                    (∃ e,
                        Erdos404.CriticalPrimeTwo.SolvesK2 x e ∧
                          (∀ (N : ℕ),
                              7 ≤ N → Erdos404.CriticalPrimeTwo.InMode ⟨3, ⋯⟩ (Erdos404.CriticalPrimeTwo.maskSet e N)) ∧
                            Erdos404.CriticalPrimeTwo.DoubleRootAt x e) →
                      ∃ c ∈ F, x ∈ Erdos404.CriticalPrimeTwo.cyl c.1 c.2 := by
  sorry

theorem Erdos404.CriticalPrimeTwo.case4bii_structure :
    ∀ {S : Finset ℕ},
      Erdos404.CriticalPrimeTwo.InMode ⟨3, ⋯⟩ S →
        Erdos404.CriticalPrimeTwo.HPolyS S = (Polynomial.X + 1) ^ 2 + 2 * Erdos404.CriticalPrimeTwo.RPolyS S ∧
          Polynomial.derivative (Erdos404.CriticalPrimeTwo.HPolyS S) = 2 * Erdos404.CriticalPrimeTwo.DPolyS S ∧
            ∀ (t : ℤ), Odd (Polynomial.eval t (Polynomial.derivative (Erdos404.CriticalPrimeTwo.DPolyS S))) := by
  sorry

theorem Erdos404.CriticalPrimeTwo.odd_deriv_simple_modes :
    ∀ {mode : Fin 4},
      ↑mode < 3 →
        ∀ {S : Finset ℕ},
          Erdos404.CriticalPrimeTwo.InMode mode S →
            ∀ (t : ℤ), Odd (Polynomial.eval t (Polynomial.derivative (Erdos404.CriticalPrimeTwo.ReducedPoly mode S))) := by
  sorry

theorem Erdos404.CriticalPrimeTwo.stopping_time_valuation_nat :
    ∀ {r xr x : ℕ},
      xr < 2 ^ r →
        x % 2 ^ r = xr →
          have m := 2 ^ r - 1 - xr;
          padicValNat 2 (Erdos404.Foundations.risingProdNat x m) = m + Erdos404.CriticalPrimeTwo.s2 xr - r ∧
            ∀ (i : ℕ), m + 1 ≤ i → 2 ^ (m + Erdos404.CriticalPrimeTwo.s2 xr) ∣ Erdos404.Foundations.risingProdNat x i := by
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

theorem Erdos404.Foundations.erdos404_compactness_equiv :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] (a : ℕ),
      Erdos404.Foundations.UnboundedVal p a ↔ Erdos404.Foundations.HasInfSeqValDiverges p a := by
  sorry

theorem Erdos404.Foundations.exact_freeze_mod16_p2 :
    ∀ {a : ℕ},
      16 ∣ a + 4 →
        Erdos404.Foundations.HasFactSumDiv 2 a (padicValNat 2 a.factorial + 3) ∧
          ¬Erdos404.Foundations.HasFactSumDiv 2 a (padicValNat 2 a.factorial + 4) := by
  sorry

theorem Erdos404.MultiRowLifting.multirow_jump_induction_with_bonus :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] {a R : ℕ},
      2 ≤ R →
        a < p →
          Erdos404.MultiRowLifting.ReachableAt p a p →
            ∀ (L : ℕ → ℕ),
              (∀ (r : ℕ), 2 ≤ r → r ≤ R → 1 ≤ L r ∧ L r < p) →
                (∀ (r : ℕ),
                    2 ≤ r →
                      r ≤ R →
                        ∀ (m : ℕ),
                          1 ≤ m →
                            m ≤ p ^ (L r - 1) →
                              ¬p ∣ m →
                                Erdos404.MultiRowLifting.CoversMod
                                  (Erdos404.MultiRowLifting.risingTerms (m * p ^ r - L r * p) (L r * p)
                                    (p ^ (r + (L r - 1))))
                                  (p ^ (r + (L r - 1)))) →
                  Erdos404.MultiRowLifting.CoversMod
                      (Erdos404.MultiRowLifting.risingTerms (p ^ (R + 1) - L R * p) (L R * p) (p ^ (R + (L R - 1))))
                      (p ^ (R + (L R - 1))) →
                    Erdos404.Foundations.HasFactSumDiv p a
                      (padicValNat p (p ^ (R + 1) - L R * p).factorial + (R + (L R - 1))) := by
  sorry

theorem Erdos404.MultiRowLifting.fourier_L1_implies_full_cover :
    ∀ {q : ℕ},
      2 ≤ q →
        ∀ (L : List ℕ),
          ∑ ξ ∈ Finset.Ioo 0 q, ∏ i, |Real.cos (Real.pi * ↑ξ * ↑L[i] / ↑q)| < 1 → Erdos404.MultiRowLifting.CoversMod L q := by
  sorry

theorem Erdos404.MultiRowLifting.p5_complete_first_row_dichotomy :
    Erdos404.Foundations.HasFactSumDiv 5 1 30 ∧
      Erdos404.Foundations.HasFactSumDiv 5 3 30 ∧
        ¬Erdos404.Foundations.HasFactSumDiv 5 2 1 ∧ ¬Erdos404.Foundations.HasFactSumDiv 5 4 1 := by
  sorry

end