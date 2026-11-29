module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt c27614eeca49; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.JuknaSchnitgerMinRank.PartMat
--   OpenMath.JuknaSchnitgerMinRank.opt
--   OpenMath.JuknaSchnitgerMinRank.fourierLP
--   OpenMath.JuknaSchnitgerMinRank.minRank
--   OpenMath.JuknaSchnitgerMinRank.idPartMat
--   OpenMath.JuknaSchnitgerMinRank.idStarPartMat
--   OpenMath.Lautemann1998QgrpunBcCfl.InBCCFLStar
--   OpenMath.Lautemann1998QgrpunBcCfl.L_xor
--   OpenMath.Lautemann1998QgrpunBcCfl.Sigma3
--   OpenMath.Lautemann1998QgrpunBcCfl.InBCCFL
--   OpenMath.Lautemann1998QgrpunBcCfl.InFOQGrpUn
--   OpenMath.Valiant1992Depth3Permutations.gammaVal
--   OpenMath.Valiant1992Depth3Permutations.BipartiteGraph
--   OpenMath.Valiant1992Depth3Permutations.BroadcastProtocol
--   OpenMath.Valiant1992Depth3Permutations.CommonNodeCircuit
--   OpenMath.Valiant1992Depth3Permutations.GuessingStrategy
--   OpenMath.Valiant1992Depth3Permutations.winningInputs

theorem OpenMath.JuknaSchnitgerMinRank.fourierLP_le_two_pow_div_opt :
    ∀ {m n : ℕ}
      (A : OpenMath.JuknaSchnitgerMinRank.PartMat (ZMod 2) m n),
      1 ≤ OpenMath.JuknaSchnitgerMinRank.opt A ∧
        OpenMath.JuknaSchnitgerMinRank.fourierLP A ≤ 2 ^ n / ↑(OpenMath.JuknaSchnitgerMinRank.opt A) := by
  sorry

theorem OpenMath.JuknaSchnitgerMinRank.prop4_fourier_lp_collapse :
    ∀ (r : ℕ),
      1 ≤ r →
        OpenMath.JuknaSchnitgerMinRank.minRank (OpenMath.JuknaSchnitgerMinRank.idPartMat r) = r ∧
          OpenMath.JuknaSchnitgerMinRank.fourierLP (OpenMath.JuknaSchnitgerMinRank.idPartMat r) = ↑r + 1 ∧
            OpenMath.JuknaSchnitgerMinRank.minRank (OpenMath.JuknaSchnitgerMinRank.idStarPartMat r) = r ∧
              OpenMath.JuknaSchnitgerMinRank.fourierLP (OpenMath.JuknaSchnitgerMinRank.idStarPartMat r) = ↑r + 1 := by
  sorry

theorem OpenMath.Lautemann1998QgrpunBcCfl.theorem2_L_xor_not_in_BCCFLStar :
    ¬OpenMath.Lautemann1998QgrpunBcCfl.InBCCFLStar
        OpenMath.Lautemann1998QgrpunBcCfl.L_xor := by
  sorry

theorem OpenMath.Lautemann1998QgrpunBcCfl.corollary_BCCFL_strict_subset_FOQGrpUn :
    (∀
        (L : Language OpenMath.Lautemann1998QgrpunBcCfl.Sigma3),
        OpenMath.Lautemann1998QgrpunBcCfl.InBCCFL L → OpenMath.Lautemann1998QgrpunBcCfl.InFOQGrpUn L) ∧
      ∃ L, OpenMath.Lautemann1998QgrpunBcCfl.InFOQGrpUn L ∧ ¬OpenMath.Lautemann1998QgrpunBcCfl.InBCCFL L := by
  sorry

theorem OpenMath.Valiant1992Depth3Permutations.theorem4_general_average_degree :
    ∀ {d : ℕ},
      2 ≤ d →
        ∀ {δ : ℝ},
          0 < δ →
            δ < 1 - OpenMath.Valiant1992Depth3Permutations.gammaVal ↑d →
              ∀ {n : ℕ},
                2 * (1 + ↑d * ↑⌈4 * ↑d / δ⌉₊) / δ ^ 2 * Real.log ↑⌈4 / δ⌉₊ < ↑n →
                  ∀ (G : OpenMath.Valiant1992Depth3Permutations.BipartiteGraph n),
                    G.edgeCount ≤ d * n →
                      ∃ k,
                        (1 - OpenMath.Valiant1992Depth3Permutations.gammaVal ↑d - δ) * ↑n < ↑k ∧
                          ∃ π,
                            G.HasAcyclicSubdigraph π k ∧
                              ∀ (A : Type) [inst : Fintype A],
                                2 ≤ Fintype.card A →
                                  (∀ (w : ℕ) (a : OpenMath.Valiant1992Depth3Permutations.BroadcastProtocol G π A w),
                                      Fintype.card A ^ k ≤ w) ∧
                                    (∀ (m : ℕ) (a : OpenMath.Valiant1992Depth3Permutations.CommonNodeCircuit G π A m),
                                        k ≤ m) ∧
                                      ∀ (strat : OpenMath.Valiant1992Depth3Permutations.GuessingStrategy G π A),
                                        (OpenMath.Valiant1992Depth3Permutations.winningInputs G π A strat).card ≤
                                          Fintype.card A ^ (n - k) := by
  sorry

theorem OpenMath.Valiant1992Depth3Permutations.small_n_counterexamples :
    ∀ (n : ℕ),
      1 ≤ n →
        n ≤ 6 →
          ∃ G,
            G.MaxDeg 3 ∧
              ∀ (π : Equiv.Perm (Fin n)),
                Nonempty (OpenMath.Valiant1992Depth3Permutations.CommonNodeCircuit G π Bool (n / 2)) := by
  sorry

end