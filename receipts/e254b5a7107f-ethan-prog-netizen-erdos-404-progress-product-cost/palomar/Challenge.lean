module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt e254b5a7107f; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos404.FourFamilies.cost4
--   Erdos404.FourFamilies.spent
--   Erdos404.FourFamilies.seed
--   Erdos404.FourFamilies.retune

theorem Erdos404.FourFamilies.product_cost :
    ∀ {p H : ℕ} (A B C D' : Erdos404.OddPrimeTailEngine.UniformRowWords p H) (k : ℕ),
      4 * Erdos404.FourFamilies.cost4 A B C D' k ≤ Erdos404.SparseTail.mass A B k * Erdos404.SparseTail.mass C D' k := by
  sorry

theorem Erdos404.FourFamilies.recursive_step :
    ∀ {p H : ℕ} [hp : Fact (Nat.Prime p)]
      (A B C D' : Erdos404.OddPrimeTailEngine.UniformRowWords p H),
      1 ≤ H →
        ∀ (n : ℕ),
          4 * (Erdos404.FourFamilies.spent A B C D' (n + 1) - Erdos404.FourFamilies.spent A B C D' n) ≤
            Erdos404.SparseTail.excess A B (n + 1) * Erdos404.SparseTail.excess C D' (n + 1) := by
  sorry

theorem Erdos404.FourFamilies.four_seed :
    ∀ {p H : ℕ} [hp : Fact (Nat.Prime p)],
      10 ^ 20 ≤ Real.log ↑p →
        Erdos404.PeriodicSelection.width p + 3 ≤ H →
          H ≤ 2 * Erdos404.PeriodicSelection.width p + 5 →
            have M := p ^ (2 * Erdos404.PeriodicSelection.width p + 1);
            ∃ A B C D, Erdos404.FourFamilies.seed A B C D M ∧ Erdos404.FourFamilies.spent A B C D M < 1 / 16384 := by
  sorry

theorem Erdos404.FourFamilies.stabilize :
    ∀ {p H M : ℕ},
      (∀ N ≥ M,
          ∃ A B C D,
            Erdos404.FourFamilies.seed A B C D M ∧
              ∑ n ∈ Finset.Icc (M + 1) N, Erdos404.SparseTail.excess A B n * Erdos404.SparseTail.excess C D n ≤ 3) →
        ∃ A B C D,
          Erdos404.FourFamilies.seed A B C D M ∧
            ∀ N ≥ M, ∑ n ∈ Finset.Icc (M + 1) N, Erdos404.SparseTail.excess A B n * Erdos404.SparseTail.excess C D n ≤ 3 := by
  sorry

theorem Erdos404.FourFamilies.product_Q3 :
    ∀ {p H : ℕ} [hp : Fact (Nat.Prime p)]
      (A B C D' : Erdos404.OddPrimeTailEngine.UniformRowWords p H),
      3 ≤ p →
        1 ≤ H →
          ∀ {M : ℕ},
            Erdos404.FourFamilies.seed A B C D' M →
              (∀ N ≥ M,
                  ∑ n ∈ Finset.Icc (M + 1) N, Erdos404.SparseTail.excess A B n * Erdos404.SparseTail.excess C D' n ≤ 3) →
                Erdos404.Foundations.UnboundedVal p 1 ∧ Erdos404.Foundations.HasInfSeqValDiverges p 1 := by
  sorry

theorem Erdos404.FourFamilies.retune_Q3 :
    ∀ {p H : ℕ} [hp : Fact (Nat.Prime p)],
      10 ^ 20 ≤ Real.log ↑p →
        Erdos404.PeriodicSelection.width p + 3 ≤ H →
          H ≤ 2 * Erdos404.PeriodicSelection.width p + 5 →
            (∀ n ≥ p ^ (2 * Erdos404.PeriodicSelection.width p + 1),
                Erdos404.FourFamilies.retune p H (p ^ (2 * Erdos404.PeriodicSelection.width p + 1)) n) →
              Erdos404.Foundations.UnboundedVal p 1 ∧ Erdos404.Foundations.HasInfSeqValDiverges p 1 := by
  sorry

theorem Erdos404.FullDepth.extended :
    ∀ {p H : ℕ} [hp : Fact (Nat.Prime p)],
      10 ^ 20 ≤ Real.log ↑p →
        Erdos404.PeriodicSelection.width p + 3 ≤ H →
          H ≤ 2 * Erdos404.PeriodicSelection.width p + 5 →
            have R := Erdos404.PeriodicSelection.width p;
            have D := R - 1;
            have M := p ^ (2 * R + 1);
            have b := Erdos404.DeepSelection.bound p H (2 * R + 2) M;
            Erdos404.Foundations.HasFactSumDiv p 1 (padicValNat p p.factorial + Erdos404.SparseTail.cutoff p H (M + 1)) ∧
              ∃ U V,
                (∀ (i j : Fin (p ^ (2 * H))), Disjoint (U.word i) (V.word j)) ∧
                  ∑ n ∈ Finset.Icc 1 M, Erdos404.SparseTail.excess U V n ≤ b ∧
                    b < 1 / 64 ∧
                      ∑ n ∈ Finset.Icc 1 M, Erdos404.PeriodicSelection.lowRatio U V D n < 1 / 64 ∧
                        ∑ n ∈ Finset.Icc 1 M with p ^ D ∣ n, Erdos404.PeriodicSelection.highRatio U V D n < 1 / 64 ∧
                          Erdos404.OddPrimeTailEngine.Wk U V (Erdos404.SparseTail.cutoff p H (M + 1)) ↑p < 1 ∧
                            (∀ (a : ℕ),
                                ∑ n ∈ Finset.Ioc a (a + M), Erdos404.PeriodicSelection.lowRatio U V (2 * R + 1) n ≤ b / 2) ∧
                              (∀ (a : ℕ),
                                  ∑ n ∈ Finset.Ioc a (a + M) with ¬M ∣ n, Erdos404.BlockTransfer.ratio U V n ≤ b / 2) ∧
                                (2 * R + 5 ≤ H → ∀ (r : ℕ), 2 * 4 ^ r ≤ M → Erdos404.MultiPrimeEstimate.localTest U V r) := by
  sorry

end