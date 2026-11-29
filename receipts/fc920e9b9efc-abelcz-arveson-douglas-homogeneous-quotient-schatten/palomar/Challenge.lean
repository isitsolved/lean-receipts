module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt fc920e9b9efc; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   AD470.DAGrade.Graded
--   AD470.DAGrade.private_quotient_block_shift
--   AD470.DAGrade.qComm
--   AD470.DAGrade.idealBlock
--   AD470.DAGrade.ambientCoordinateShift
--   AD470.DAGrade.private_quotient_shift
--   AD470.DAGrade.quotientBlock
--   AD470.DAGrade.polynomialIdealSpan

theorem AD470.DAGrade.homogeneous_quotient_schatten :
    ∀ {d : ℕ} (I : Ideal (AD470.Poly d)),
      I ≠ ⊤ →
        AD470.DAGrade.Graded I →
          ∀ (r : ℕ),
            ringKrullDim (AD470.Poly d ⧸ MvPolynomial.vanishingIdeal (MvPolynomial.zeroLocus I)) ≤ ↑r →
              ∀ (p : ℝ),
                ↑r < p →
                  ∀ (i j : Fin d),
                    IsCompactOperator
                        ⇑(AD470.PrivateShift.globalComm (AD470.DAGrade.private_quotient_block_shift I i)
                            (AD470.DAGrade.private_quotient_block_shift I j) ⋯ ⋯) ∧
                      AD470.PrivateSchatten.HasSummableSingularValues p (AD470.DAGrade.qComm I i j) := by
  sorry

theorem AD470.DAGrade.exact_compressed_coordinate_conjugacy :
    ∀ {d : ℕ} (I : Ideal (AD470.Poly d)) (i : Fin d)
      (x : ↥(lp (AD470.PrivateAmbient.orthFamily (AD470.DAGrade.idealBlock I)) 2)),
      (AD470.PrivateAmbient.orthogonalPacketsEquiv (AD470.DAGrade.idealBlock I)).symm
          ((AD470.PrivateAmbient.ambientCompression (AD470.DAGrade.idealBlock I) (AD470.DAGrade.ambientCoordinateShift i))
            ((AD470.PrivateAmbient.orthogonalPacketsEquiv (AD470.DAGrade.idealBlock I)) x)) =
        (AD470.DAGrade.private_quotient_shift I i) x := by
  sorry

theorem AD470.DAGrade.exactQuotientIso :
    {d : ℕ} →
      (I : Ideal (AD470.Poly d)) →
        AD470.DAGrade.Graded I →
          ↥(lp (fun n => ↥(AD470.DAGrade.quotientBlock I n)) 2) ≃ₗᵢ[ℂ]
            ↥(AD470.DAGrade.polynomialIdealSpan I).topologicalClosureᗮ := by
  sorry

end