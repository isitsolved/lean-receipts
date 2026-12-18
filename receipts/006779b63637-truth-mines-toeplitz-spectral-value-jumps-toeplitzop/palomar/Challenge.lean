module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 006779b63637; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ToeplitzSpectralValueJumps.toeplitzOp
--   ToeplitzSpectralValueJumps.laurentOfPoly
--   ToeplitzSpectralValueJumps.toeplitzPolyOp
--   ToeplitzSpectralValueJumps.SatisfiesBGConjecture23
--   ToeplitzSpectralValueJumps.laurentBandBound
--   ToeplitzSpectralValueJumps.cubicPoly
--   ToeplitzSpectralValueJumps.projE0
--   ToeplitzSpectralValueJumps.rankOneOp
--   ToeplitzSpectralValueJumps.e0
--   ToeplitzSpectralValueJumps.cubicSpec
--   ToeplitzSpectralValueJumps.transferOp
--   ToeplitzSpectralValueJumps.loopInterior.indicator
--   ToeplitzSpectralValueJumps.spectralValueSetOpen
--   ToeplitzSpectralValueJumps.spectralValueSetClosed
--   ToeplitzSpectralValueJumps.loopInterior
--   ToeplitzSpectralValueJumps.Ell2Nat

theorem ToeplitzSpectralValueJumps.toeplitzOp_laurentOfPoly :
    ∀ (p : Polynomial ℂ),
      ToeplitzSpectralValueJumps.toeplitzOp (ToeplitzSpectralValueJumps.laurentOfPoly p) =
        ToeplitzSpectralValueJumps.toeplitzPolyOp p := by
  sorry

theorem ToeplitzSpectralValueJumps.spectrum_toeplitzPolyOp :
    ∀ (p : Polynomial ℂ),
      spectrum ℂ (ToeplitzSpectralValueJumps.toeplitzPolyOp p) = (fun z => Polynomial.eval z p) '' Metric.closedBall 0 1 := by
  sorry

theorem ToeplitzSpectralValueJumps.satisfiesBGConjecture23_of_isConnected_resolventSet :
    ∀ {H : Type u_1}
      [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H] [CompleteSpace H] (A B C : H →L[ℂ] H),
      IsCompactOperator ⇑B ∨ IsCompactOperator ⇑C →
        IsConnected (spectrum ℂ A)ᶜ → ToeplitzSpectralValueJumps.SatisfiesBGConjecture23 A B C := by
  sorry

theorem ToeplitzSpectralValueJumps.cubic_bgConjecture23_counterexample :
    ToeplitzSpectralValueJumps.laurentBandBound
        (ToeplitzSpectralValueJumps.laurentOfPoly ToeplitzSpectralValueJumps.cubicPoly) 0 3 ∧
      ∃ L,
        have B := ToeplitzSpectralValueJumps.projE0;
        have C := ToeplitzSpectralValueJumps.rankOneOp ToeplitzSpectralValueJumps.e0 L;
        IsCompactOperator ⇑B ∧
          IsCompactOperator ⇑C ∧
            (∀ lam ∈ ToeplitzSpectralValueJumps.cubicSpecᶜ,
                ToeplitzSpectralValueJumps.transferOp
                    (ToeplitzSpectralValueJumps.toeplitzPolyOp ToeplitzSpectralValueJumps.cubicPoly) B C lam =
                  ToeplitzSpectralValueJumps.loopInterior.indicator (fun x => 1) lam • ToeplitzSpectralValueJumps.projE0) ∧
              ¬ToeplitzSpectralValueJumps.SatisfiesBGConjecture23
                    (ToeplitzSpectralValueJumps.toeplitzPolyOp ToeplitzSpectralValueJumps.cubicPoly) B C ∧
                ((∀ (ε : ℝ),
                      0 < ε →
                        ε < 1 →
                          ToeplitzSpectralValueJumps.spectralValueSetOpen
                                (ToeplitzSpectralValueJumps.toeplitzPolyOp ToeplitzSpectralValueJumps.cubicPoly) B C ε =
                              ToeplitzSpectralValueJumps.cubicSpec ∧
                            ToeplitzSpectralValueJumps.spectralValueSetClosed
                                (ToeplitzSpectralValueJumps.toeplitzPolyOp ToeplitzSpectralValueJumps.cubicPoly) B C ε =
                              ToeplitzSpectralValueJumps.cubicSpec) ∧
                    (ToeplitzSpectralValueJumps.spectralValueSetOpen
                            (ToeplitzSpectralValueJumps.toeplitzPolyOp ToeplitzSpectralValueJumps.cubicPoly) B C 1 =
                          ToeplitzSpectralValueJumps.cubicSpec ∧
                        ToeplitzSpectralValueJumps.spectralValueSetClosed
                            (ToeplitzSpectralValueJumps.toeplitzPolyOp ToeplitzSpectralValueJumps.cubicPoly) B C 1 =
                          ToeplitzSpectralValueJumps.cubicSpec ∪ ToeplitzSpectralValueJumps.loopInterior) ∧
                      ∀ (ε : ℝ),
                        1 < ε →
                          ToeplitzSpectralValueJumps.spectralValueSetOpen
                                (ToeplitzSpectralValueJumps.toeplitzPolyOp ToeplitzSpectralValueJumps.cubicPoly) B C ε =
                              ToeplitzSpectralValueJumps.cubicSpec ∪ ToeplitzSpectralValueJumps.loopInterior ∧
                            ToeplitzSpectralValueJumps.spectralValueSetClosed
                                (ToeplitzSpectralValueJumps.toeplitzPolyOp ToeplitzSpectralValueJumps.cubicPoly) B C ε =
                              ToeplitzSpectralValueJumps.cubicSpec ∪ ToeplitzSpectralValueJumps.loopInterior) ∧
                  1 / 1000 ≤
                      Metric.hausdorffDist ToeplitzSpectralValueJumps.cubicSpec
                        (ToeplitzSpectralValueJumps.cubicSpec ∪ ToeplitzSpectralValueJumps.loopInterior) ∧
                    IsCompact ToeplitzSpectralValueJumps.cubicSpec ∧
                      IsCompact (ToeplitzSpectralValueJumps.cubicSpec ∪ ToeplitzSpectralValueJumps.loopInterior) := by
  sorry

theorem ToeplitzSpectralValueJumps.cubic_orthogonalProjection_counterexample :
    ∃ v,
      v ≠ 0 ∧
        inner ℂ v ToeplitzSpectralValueJumps.e0 = 0 ∧
          have B := (ℂ ∙ ToeplitzSpectralValueJumps.e0).starProjection;
          have C := (ℂ ∙ v).starProjection;
          IsCompactOperator ⇑B ∧
            IsCompactOperator ⇑C ∧
              (∀ lam ∈ ToeplitzSpectralValueJumps.cubicSpecᶜ,
                  ‖ToeplitzSpectralValueJumps.transferOp
                        (ToeplitzSpectralValueJumps.toeplitzPolyOp ToeplitzSpectralValueJumps.cubicPoly) B C lam‖ =
                    ToeplitzSpectralValueJumps.loopInterior.indicator (fun x => ‖v‖⁻¹) lam) ∧
                ¬ToeplitzSpectralValueJumps.SatisfiesBGConjecture23
                      (ToeplitzSpectralValueJumps.toeplitzPolyOp ToeplitzSpectralValueJumps.cubicPoly) B C ∧
                  (∀ (ε : ℝ),
                      0 < ε →
                        ∀ (lam : ℂ),
                          lam ∈
                              ToeplitzSpectralValueJumps.spectralValueSetOpen
                                (ToeplitzSpectralValueJumps.toeplitzPolyOp ToeplitzSpectralValueJumps.cubicPoly) B C ε ↔
                            lam ∈ ToeplitzSpectralValueJumps.cubicSpec ∨
                              lam ∈ ToeplitzSpectralValueJumps.loopInterior ∧ ‖v‖ < ε) ∧
                    ∀ (ε : ℝ),
                      0 < ε →
                        ∀ (lam : ℂ),
                          lam ∈
                              ToeplitzSpectralValueJumps.spectralValueSetClosed
                                (ToeplitzSpectralValueJumps.toeplitzPolyOp ToeplitzSpectralValueJumps.cubicPoly) B C ε ↔
                            lam ∈ ToeplitzSpectralValueJumps.cubicSpec ∨
                              lam ∈ ToeplitzSpectralValueJumps.loopInterior ∧ ‖v‖ ≤ ε := by
  sorry

theorem ToeplitzSpectralValueJumps.isConnected_resolventSet_of_bandSpan_le_two :
    ∀ {a : ℤ →₀ ℂ} {p q : ℕ},
      ToeplitzSpectralValueJumps.laurentBandBound a p q →
        p + q ≤ 2 → IsConnected (spectrum ℂ (ToeplitzSpectralValueJumps.toeplitzOp a))ᶜ := by
  sorry

theorem ToeplitzSpectralValueJumps.satisfiesBGConjecture23_of_bandSpan_le_two :
    ∀ {a : ℤ →₀ ℂ} {p q : ℕ},
      ToeplitzSpectralValueJumps.laurentBandBound a p q →
        p + q ≤ 2 →
          ∀ (B C : ToeplitzSpectralValueJumps.Ell2Nat →L[ℂ] ToeplitzSpectralValueJumps.Ell2Nat),
            IsCompactOperator ⇑B ∨ IsCompactOperator ⇑C →
              ToeplitzSpectralValueJumps.SatisfiesBGConjecture23 (ToeplitzSpectralValueJumps.toeplitzOp a) B C := by
  sorry

theorem ToeplitzSpectralValueJumps.three_le_bandSpan_cubicPoly :
    ∀ {p q : ℕ},
      ToeplitzSpectralValueJumps.laurentBandBound
          (ToeplitzSpectralValueJumps.laurentOfPoly ToeplitzSpectralValueJumps.cubicPoly) p q →
        3 ≤ p + q := by
  sorry

theorem ToeplitzSpectralValueJumps.exists_rankOne_compact_hole_selector :
    ∀ (a : Polynomial ℂ) {lam₀ : ℂ},
      lam₀ ∈ (spectrum ℂ (ToeplitzSpectralValueJumps.toeplitzPolyOp a))ᶜ →
        Bornology.IsBounded (connectedComponentIn (spectrum ℂ (ToeplitzSpectralValueJumps.toeplitzPolyOp a))ᶜ lam₀) →
          ∃ L,
            have B := ToeplitzSpectralValueJumps.projE0;
            have C := ToeplitzSpectralValueJumps.rankOneOp ToeplitzSpectralValueJumps.e0 L;
            IsCompactOperator ⇑B ∧
              IsCompactOperator ⇑C ∧
                ∀ lam ∈ (spectrum ℂ (ToeplitzSpectralValueJumps.toeplitzPolyOp a))ᶜ,
                  ToeplitzSpectralValueJumps.transferOp (ToeplitzSpectralValueJumps.toeplitzPolyOp a) B C lam =
                    (connectedComponentIn (spectrum ℂ (ToeplitzSpectralValueJumps.toeplitzPolyOp a))ᶜ lam₀).indicator
                        (fun x => 1) lam •
                      ToeplitzSpectralValueJumps.projE0 := by
  sorry

theorem ToeplitzSpectralValueJumps.exists_compact_counterexample_iff_not_isConnected_resolventSet :
    ∀ (a : Polynomial ℂ),
      (∃ B C,
          (IsCompactOperator ⇑B ∨ IsCompactOperator ⇑C) ∧
            ¬ToeplitzSpectralValueJumps.SatisfiesBGConjecture23 (ToeplitzSpectralValueJumps.toeplitzPolyOp a) B C) ↔
        ¬IsConnected (spectrum ℂ (ToeplitzSpectralValueJumps.toeplitzPolyOp a))ᶜ := by
  sorry

end