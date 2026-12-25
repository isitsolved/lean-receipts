module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 8bc3c7c817fc; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos404.Foundations.risingProd
--   Erdos404.Foundations.HasFactSumDiv
--   Erdos404.Foundations.UnboundedVal
--   Erdos404.Foundations.HasInfSeqValDiverges
--   Erdos404.Foundations.InKp
--   Erdos404.MultiRowLifting.ReachableAt
--   Erdos404.MultiRowLifting.CoversMod
--   Erdos404.MultiRowLifting.risingTerms

theorem Erdos404.Foundations.factorial_dvd_risingProd :
    ∀ (x : ℤ) (i : ℕ), ↑i.factorial ∣ Erdos404.Foundations.risingProd x i := by
  sorry

theorem Erdos404.Foundations.pow_dvd_factorial_mul :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] (M : ℕ), p ^ M ∣ (p * M).factorial := by
  sorry

theorem Erdos404.Foundations.finite_witness_truncation :
    ∀ (p a M N : ℕ),
      p ^ M ∣ N.factorial →
        (Erdos404.Foundations.HasFactSumDiv p a M ↔
          ∃ S, (∀ n ∈ S, a < n ∧ n < N) ∧ p ^ M ∣ a.factorial + ∑ n ∈ S, n.factorial) := by
  sorry

theorem Erdos404.Foundations.factorial_sum_div_iff :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] (a k : ℕ) (S : Finset ℕ),
      (∀ n ∈ S, a < n) →
        (p ^ (padicValNat p a.factorial + k) ∣ a.factorial + ∑ n ∈ S, n.factorial ↔
          ↑p ^ k ∣ 1 + ∑ n ∈ S, Erdos404.Foundations.risingProd (↑a) (n - a)) := by
  sorry

theorem Erdos404.Foundations.erdos404_compactness_equiv :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] (a : ℕ),
      Erdos404.Foundations.UnboundedVal p a ↔ Erdos404.Foundations.HasInfSeqValDiverges p a := by
  sorry

theorem Erdos404.Foundations.unboundedVal_iff_inKp :
    ∀ {p : ℕ} [Fact (Nat.Prime p)] (a : ℕ),
      Erdos404.Foundations.UnboundedVal p a ↔ Erdos404.Foundations.InKp p ↑a := by
  sorry

theorem Erdos404.Foundations.finite_ap_in_every_padic_ball :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] (x₀ : ℤ) (r : ℕ),
      ∃ m E,
        1 ≤ m ∧
          r ≤ E ∧
            ↑(p ^ r) ∣ -↑m - x₀ ∧
              ∀ (a : ℕ), ↑(p ^ E) ∣ ↑a + ↑m → ¬Erdos404.Foundations.HasFactSumDiv p a (padicValNat p a.factorial + E) := by
  sorry

theorem Erdos404.Foundations.neg_congr_one_mod_q_not_in_Kp :
    ∀ {q m : ℕ},
      2 ≤ q →
        1 ≤ m →
          q ∣ m - 1 →
            ∀ (S : Finset ℕ),
              (∀ i ∈ S, 1 ≤ i) →
                1 + ∑ i ∈ S, Erdos404.Foundations.risingProd (-↑m) i ≠ 0 ∧
                  (1 + ∑ i ∈ S, Erdos404.Foundations.risingProd (-↑m) i).natAbs ≤ m.factorial := by
  sorry

theorem Erdos404.Foundations.exact_freeze_mod_p_neg1 :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] {a : ℕ},
      p ∣ a + 1 →
        Erdos404.Foundations.HasFactSumDiv p a (padicValNat p a.factorial) ∧
          ¬Erdos404.Foundations.HasFactSumDiv p a (padicValNat p a.factorial + 1) := by
  sorry

theorem Erdos404.Foundations.exact_freeze_mod_p_neg3 :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)],
      5 ≤ p →
        ∀ {a : ℕ},
          p ∣ a + 3 →
            Erdos404.Foundations.HasFactSumDiv p a (padicValNat p a.factorial) ∧
              ¬Erdos404.Foundations.HasFactSumDiv p a (padicValNat p a.factorial + 1) := by
  sorry

theorem Erdos404.Foundations.exact_freeze_mod9_p3 :
    ∀ {a : ℕ},
      9 ∣ a + 3 →
        Erdos404.Foundations.HasFactSumDiv 3 a (padicValNat 3 a.factorial + 1) ∧
          ¬Erdos404.Foundations.HasFactSumDiv 3 a (padicValNat 3 a.factorial + 2) := by
  sorry

theorem Erdos404.Foundations.exact_freeze_mod16_p2 :
    ∀ {a : ℕ},
      16 ∣ a + 4 →
        Erdos404.Foundations.HasFactSumDiv 2 a (padicValNat 2 a.factorial + 3) ∧
          ¬Erdos404.Foundations.HasFactSumDiv 2 a (padicValNat 2 a.factorial + 4) := by
  sorry

theorem Erdos404.MultiRowLifting.base_row_hits_zero_wilson :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)],
      3 ≤ p → Erdos404.MultiRowLifting.ReachableAt p 1 p := by
  sorry

theorem Erdos404.MultiRowLifting.tao_iterative_lifting_step :
    ∀ {p : ℕ} [hp : Fact (Nat.Prime p)] {a s H : ℕ},
      a < s →
        Erdos404.MultiRowLifting.ReachableAt p a s →
          Erdos404.MultiRowLifting.CoversMod
              (Erdos404.MultiRowLifting.risingTerms s H (p ^ (padicValNat p (s + H).factorial - padicValNat p s.factorial)))
              (p ^ (padicValNat p (s + H).factorial - padicValNat p s.factorial)) →
            Erdos404.MultiRowLifting.ReachableAt p a (s + H) := by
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

end