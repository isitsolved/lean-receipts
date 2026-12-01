module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 6636ecb3b4d2; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Agrawal2011DetImmanants.jacobianMinor
--   OpenMath.Agrawal2011DetImmanants.projMatrix
--   OpenMath.Agrawal2011DetImmanants.BlockPartition
--   OpenMath.Agrawal2011DetImmanants.symbolicMatrix
--   OpenMath.Jukna2006UnboundedQuadratic.LStar
--   OpenMath.Jukna2006UnboundedQuadratic.quadFunc
--   OpenMath.Jukna2006UnboundedQuadratic.vertexCoverNum
--   OpenMath.Jukna2006UnboundedQuadratic.maxDegree
--   OpenMath.Jukna2006UnboundedQuadratic.CStar
--   OpenMath.Jukna2013InPlaceXorGap.xorComplexity
--   OpenMath.Jukna2013InPlaceXorGap.cycleMatrix
--   OpenMath.Jukna2013InPlaceXorGap.xorComplexityZeroFanout
--   OpenMath.Jukna2013InPlaceXorGap.inPlaceXorComplexity

theorem OpenMath.Agrawal2011DetImmanants.counterexample_2_2_4_16_256 :
    ∀ (n : ℕ),
      65816 ≤ n →
        ∃ P,
          P.totalSize = 280 ∧
            Fintype.card P.PivotTuple = 65536 ∧
              P.rankBound = 12865 ∧
                (∃ Y, Disjoint P.support Y ∧ Nonempty (P.PivotTuple ≃ ↥Y)) ∧
                  ∀ (R : Type) [inst : CommRing R] (Y : Finset (Fin n)),
                    Disjoint P.support Y →
                      ∀ (eY : P.PivotTuple ≃ ↥Y) (ρ : Fin n × Fin n → Option R),
                        OpenMath.Agrawal2011DetImmanants.jacobianMinor (OpenMath.Agrawal2011DetImmanants.projMatrix ρ) P Y
                            eY =
                          0 := by
  sorry

theorem OpenMath.Agrawal2011DetImmanants.refutation_minor_conjecture :
    ∀ (R : Type) [inst : CommRing R],
      ¬∃ N₀,
          ∀ (n : ℕ),
            N₀ ≤ n →
              ∀ (t : ℕ) (P : OpenMath.Agrawal2011DetImmanants.BlockPartition n t) (Y : Finset (Fin n)),
                Disjoint P.support Y →
                  ∀ (eY : P.PivotTuple ≃ ↥Y),
                    OpenMath.Agrawal2011DetImmanants.jacobianMinor (OpenMath.Agrawal2011DetImmanants.symbolicMatrix R n) P Y
                        eY ≠
                      0 := by
  sorry

theorem OpenMath.Jukna2006UnboundedQuadratic.refutation_problem8_1 :
    (¬∃ V x G,
          (∀ (k : ℕ), (G k).edgeFinset.Nonempty) ∧
            ∀ (ε : ℝ),
              0 < ε →
                ∃ k,
                  ↑(OpenMath.Jukna2006UnboundedQuadratic.LStar (OpenMath.Jukna2006UnboundedQuadratic.quadFunc (G k))) <
                    ε *
                      (↑(OpenMath.Jukna2006UnboundedQuadratic.vertexCoverNum (G k)) /
                        ↑(OpenMath.Jukna2006UnboundedQuadratic.maxDegree (G k)))) ∧
      ¬∃ V x G,
          (∀ (k : ℕ), (G k).edgeFinset.Nonempty) ∧
            ∀ (ε : ℝ),
              0 < ε →
                ∃ k,
                  ↑(OpenMath.Jukna2006UnboundedQuadratic.CStar (OpenMath.Jukna2006UnboundedQuadratic.quadFunc (G k))) <
                    ε *
                      √(↑(OpenMath.Jukna2006UnboundedQuadratic.vertexCoverNum (G k)) /
                          ↑(OpenMath.Jukna2006UnboundedQuadratic.maxDegree (G k))) := by
  sorry

theorem OpenMath.Jukna2006UnboundedQuadratic.refutation_problem21 :
    (¬∃ V x G,
          (∀ (k : ℕ), (G k).edgeFinset.Nonempty) ∧
            ∀ (ε : ℝ),
              0 < ε →
                ∃ k,
                  ↑(OpenMath.Jukna2006UnboundedQuadratic.LStar (OpenMath.Jukna2006UnboundedQuadratic.quadFunc (G k))) <
                    ε * ↑(G k).edgeFinset.card / ↑(OpenMath.Jukna2006UnboundedQuadratic.maxDegree (G k)) ^ 2) ∧
      ¬∃ V x G,
          (∀ (k : ℕ), (G k).edgeFinset.Nonempty) ∧
            ∀ (ε : ℝ),
              0 < ε →
                ∃ k,
                  ↑(OpenMath.Jukna2006UnboundedQuadratic.CStar (OpenMath.Jukna2006UnboundedQuadratic.quadFunc (G k))) <
                    ε * (√↑(G k).edgeFinset.card / ↑(OpenMath.Jukna2006UnboundedQuadratic.maxDegree (G k))) := by
  sorry

theorem OpenMath.Jukna2013InPlaceXorGap.theorem4_explicit_separation :
    ∀ (n : ℕ) (hn : 4 ≤ n),
      OpenMath.Jukna2013InPlaceXorGap.xorComplexity (OpenMath.Jukna2013InPlaceXorGap.cycleMatrix n ⋯) = 2 * n ∧
        OpenMath.Jukna2013InPlaceXorGap.xorComplexityZeroFanout (OpenMath.Jukna2013InPlaceXorGap.cycleMatrix n ⋯) = 2 * n ∧
          OpenMath.Jukna2013InPlaceXorGap.inPlaceXorComplexity (OpenMath.Jukna2013InPlaceXorGap.cycleMatrix n ⋯) =
              3 * n - 3 ∧
            OpenMath.Jukna2013InPlaceXorGap.xorComplexity (OpenMath.Jukna2013InPlaceXorGap.cycleMatrix n ⋯) <
                OpenMath.Jukna2013InPlaceXorGap.inPlaceXorComplexity (OpenMath.Jukna2013InPlaceXorGap.cycleMatrix n ⋯) ∧
              OpenMath.Jukna2013InPlaceXorGap.inPlaceXorComplexity (OpenMath.Jukna2013InPlaceXorGap.cycleMatrix n ⋯) -
                    OpenMath.Jukna2013InPlaceXorGap.xorComplexity (OpenMath.Jukna2013InPlaceXorGap.cycleMatrix n ⋯) =
                  n - 3 ∧
                ↑(OpenMath.Jukna2013InPlaceXorGap.inPlaceXorComplexity (OpenMath.Jukna2013InPlaceXorGap.cycleMatrix n ⋯)) /
                    ↑(OpenMath.Jukna2013InPlaceXorGap.xorComplexity (OpenMath.Jukna2013InPlaceXorGap.cycleMatrix n ⋯)) =
                  3 / 2 - 3 / (2 * ↑n) := by
  sorry

theorem OpenMath.Jukna2013InPlaceXorGap.affirmative_jukna_sergeev_followup :
    (∃ n A,
        OpenMath.Jukna2013InPlaceXorGap.xorComplexity A < OpenMath.Jukna2013InPlaceXorGap.inPlaceXorComplexity A) ∧
      ∀ (M : ℕ),
        ∃ n A, OpenMath.Jukna2013InPlaceXorGap.xorComplexity A + M ≤ OpenMath.Jukna2013InPlaceXorGap.inPlaceXorComplexity A := by
  sorry

end