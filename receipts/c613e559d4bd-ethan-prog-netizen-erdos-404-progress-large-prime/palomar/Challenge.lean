module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt c613e559d4bd; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos404.JointPeaks.depth
--   Erdos404.JointPeaks.peaks
--   Erdos404.JointPeaks.core
--   Erdos404.JointPeaks.remaining
--   Erdos404.WeightedPeaks.retained
--   Erdos404.WeightedPeaks.heavy
--   Erdos404.WeightedPeaks.scaleFactor
--   Erdos404.WeightedPeaks.weight
--   Erdos404.WeightedPeaks.cancelling
--   Erdos404.RowCancellation.exceptions
--   Erdos404.RowCancellation.freePositions
--   Erdos404.RowCancellation.floorLoss
--   Erdos404.WeightedPeaks.totalDeficit
--   Erdos404.RowCancellation.accepts
--   Erdos404.RowCancellation.free
--   Erdos404.AdjacentRows.prepared
--   Erdos404.RowCancellation.controlled
--   Erdos404.WeightedPeaks.rowLoss
--   Erdos404.AdjacentRows.needed
--   Erdos404.AdjacentRows.fits

theorem Erdos404.JointPeaks.large_prime :
    ∀ {p H : ℕ} [hp : Fact (Nat.Prime p)],
      10 ^ 20 ≤ Real.log ↑p →
        Erdos404.PeriodicSelection.width p + 3 ≤ H →
          H ≤ 2 * Erdos404.PeriodicSelection.width p + 5 →
            have M := p ^ (2 * Erdos404.PeriodicSelection.width p + 1);
            have K := Erdos404.SparseTail.cutoff p H (M + 1);
            ∃ A B C D,
              Erdos404.FourFamilies.seed A B C D M ∧
                Erdos404.FourFamilies.spent A B C D M < 1 / 16384 ∧
                  (∀ k ≥ p ^ (2 * H),
                      ∀ (u : ℕ),
                        have l := (k + 1) / 2;
                        have j := Erdos404.JointPeaks.depth p k;
                        {v ∈ Finset.range (p ^ l) | u + p ^ (k - l) * v ∈ Erdos404.JointPeaks.peaks A B C D j k}.card *
                            p ^ ((8 * H - 8) * j) ≤
                          p ^ l) ∧
                    (∀ k ≥ p ^ (2 * H),
                        Erdos404.FourFamilies.cost4 A B C D k ≤
                          Erdos404.JointPeaks.core A B C D (Erdos404.JointPeaks.depth p k) k + 1 / ↑k ^ 2) ∧
                      ((∀ L ≥ K, Erdos404.JointPeaks.remaining A B C D K L ≤ 3 / 4) →
                        Erdos404.Foundations.UnboundedVal p 1 ∧ Erdos404.Foundations.HasInfSeqValDiverges p 1) := by
  sorry

theorem Erdos404.WeightedPeaks.failure_witness :
    ∀ {p H : ℕ} [hp : Fact (Nat.Prime p)]
      (A B C D : Erdos404.OddPrimeTailEngine.UniformRowWords p H),
      2 ^ 100 ≤ p →
        100 ≤ H →
          ∀ {M : ℕ},
            1 ≤ M →
              Erdos404.FourFamilies.seed A B C D M →
                ¬Erdos404.Foundations.UnboundedVal p 1 →
                  have K := Erdos404.SparseTail.cutoff p H (M + 1);
                  ∃ k > K,
                    ↑K / 2 * (1 / ↑k ^ 2) < Erdos404.WeightedPeaks.retained A B C D k ∧
                      (Erdos404.WeightedPeaks.heavy A B C D k).card ≤ k ^ 2 * p ^ (2 * Erdos404.JointPeaks.depth p k) ∧
                        ∃ t ∈ Erdos404.JointPeaks.peaks A B C D (Erdos404.JointPeaks.depth p k) k,
                          1 < Erdos404.WeightedPeaks.scaleFactor p H k * √(Erdos404.WeightedPeaks.weight A B C D k t) ∧
                            ∀ (δ : ℝ),
                              ↑(Erdos404.WeightedPeaks.cancelling A B C D k t δ).card * δ <
                                4 * ↑(Erdos404.JointPeaks.depth p k) * Real.log ↑p := by
  sorry

theorem Erdos404.RowCancellation.obstruction_code :
    ∀ {p H : ℕ} [hp : Fact (Nat.Prime p)]
      (A B C D : Erdos404.OddPrimeTailEngine.UniformRowWords p H),
      2 ^ 100 ≤ p →
        100 ≤ H →
          ∀ {M : ℕ},
            1 ≤ M →
              Erdos404.FourFamilies.seed A B C D M →
                ¬Erdos404.Foundations.UnboundedVal p 1 →
                  have K := Erdos404.SparseTail.cutoff p H (M + 1);
                  ∃ k > K,
                    ↑K / 2 * (1 / ↑k ^ 2) < Erdos404.WeightedPeaks.retained A B C D k ∧
                      ∃ t ∈ Erdos404.WeightedPeaks.heavy A B C D k,
                        have E := Erdos404.RowCancellation.exceptions A B C D k t;
                        ↑E.card < 8 * ↑(Erdos404.JointPeaks.depth p k) * Real.log ↑p ∧
                          (Erdos404.RowCancellation.freePositions p H k E).card ≤
                              2 * ((k + 1) / p ^ (2 * H)) + E.card * (2 * H) ∧
                            Erdos404.RowCancellation.floorLoss p H k ≤ Erdos404.WeightedPeaks.totalDeficit A B C D k t ∧
                              ∀ s < p ^ k,
                                Erdos404.RowCancellation.accepts A B C D k s E →
                                  (∀ i < k, Erdos404.RowCancellation.free p H k E i → t / p ^ i % p = s / p ^ i % p) → t = s := by
  sorry

theorem Erdos404.AdjacentRows.adjacent :
    ∀ {p H S : ℕ} [hp : Fact (Nat.Prime p)]
      (A B C D : Erdos404.OddPrimeTailEngine.UniformRowWords p H),
      16 ≤ p ^ (2 * H) →
        Erdos404.AdjacentRows.prepared A B C D S →
          ∀ {k r m u : ℕ},
            r ≤ k →
              Erdos404.RowCancellation.controlled p (H + S) m r →
                Erdos404.OddPrimeTailEngine.rowVal p 1 m + 2 * H < r →
                  ¬p ∣ u →
                    ∀ (t : ℕ),
                      have y := t + p ^ (k - r) * u;
                      2 <
                        Erdos404.WeightedPeaks.rowLoss A B C D k y (m - 1) + Erdos404.WeightedPeaks.rowLoss A B C D k y m +
                          (Erdos404.WeightedPeaks.rowLoss A B C D k t (m - 1) +
                            Erdos404.WeightedPeaks.rowLoss A B C D k t m) := by
  sorry

theorem Erdos404.AdjacentRows.terminal :
    ∀ {p H S : ℕ} [hp : Fact (Nat.Prime p)]
      (A B C D : Erdos404.OddPrimeTailEngine.UniformRowWords p H),
      16 ≤ p ^ (2 * H) →
        Erdos404.AdjacentRows.prepared A B C D S →
          ∀ {k m t : ℕ},
            Erdos404.RowCancellation.controlled p (H + S) m k →
              Erdos404.OddPrimeTailEngine.rowVal p 1 m + 2 * H < k →
                ¬p ∣ t →
                  15 / 4 < Erdos404.WeightedPeaks.rowLoss A B C D k t (m - 1) + Erdos404.WeightedPeaks.rowLoss A B C D k t m := by
  sorry

theorem Erdos404.AdjacentRows.obstruction_code :
    ∀ {p H S : ℕ} [hp : Fact (Nat.Prime p)]
      (A B C D : Erdos404.OddPrimeTailEngine.UniformRowWords p H),
      2 ^ 100 ≤ p →
        100 ≤ H →
          ∀ {M : ℕ},
            1 ≤ M →
              Erdos404.FourFamilies.seed A B C D M →
                Erdos404.AdjacentRows.prepared A B C D S →
                  ¬Erdos404.Foundations.UnboundedVal p 1 →
                    have K := Erdos404.SparseTail.cutoff p H (M + 1);
                    ∃ k > K,
                      ↑K / 2 * (1 / ↑k ^ 2) < Erdos404.WeightedPeaks.retained A B C D k ∧
                        ∃ t ∈ Erdos404.WeightedPeaks.heavy A B C D k,
                          have E := Erdos404.RowCancellation.exceptions A B C D k t;
                          ↑E.card < 8 * ↑(Erdos404.JointPeaks.depth p k) * Real.log ↑p ∧
                            (Erdos404.AdjacentRows.needed p H S k E).card ≤
                                min (2 * ((k + 1) / p ^ (2 * H)) + E.card * (2 * H))
                                  (2 * ((k + 1) / p ^ (2 * (H + S))) + E.card * (4 * (H + S))) ∧
                              ∀ s < p ^ k,
                                Erdos404.AdjacentRows.fits A B C D k s E →
                                  (∀ i ∈ Erdos404.AdjacentRows.needed p H S k E, t / p ^ i % p = s / p ^ i % p) → t = s := by
  sorry

end