module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 0cbb2899ff71; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Research.PvsNP.Tau.l2Sq
--   Research.PvsNP.Tau.l1Norm
--   Research.PvsNP.Tau.SLP
--   Research.PvsNP.Tau.intRootCount
--   Research.PvsNP.Tau.addThreeFiveWitness.addSubCount
--   Research.PvsNP.Tau.addThreeFiveWitness.evalPoly
--   Research.PvsNP.Tau.v2Fact
--   Research.PvsNP.Tau.DiffRing
--   Research.PvsNP.Tau.der
--   Research.PvsNP.Tau.applyOps
--   Research.PvsNP.Tau.UntappedSeg
--   Research.PvsNP.Tau.SegsOrdered
--   Research.PvsNP.Tau.segNextC
--   Research.PvsNP.Tau.segFormalPoly
--   Research.PvsNP.Tau.intRootSet
--   Research.PvsNP.Tau.WellSpacedSegs
--   Research.PvsNP.Tau.nonSqMulCount

theorem Research.PvsNP.Tau.l2Sq_mul_X_sub_eq_one_sub_mul_X :
    ∀ (f : Polynomial ℤ) (r : ℤ),
      Research.PvsNP.Tau.l2Sq (f * (Polynomial.X - Polynomial.C r)) =
        Research.PvsNP.Tau.l2Sq (f * (1 - Polynomial.C r * Polynomial.X)) := by
  sorry

theorem Research.PvsNP.Tau.prod_natAbs_roots_le_l1Norm :
    ∀ {f : Polynomial ℤ},
      f ≠ 0 → ∀ (S : Finset ℤ), (∀ r ∈ S, f.IsRoot r) → (∀ r ∈ S, r ≠ 0) → ∏ r ∈ S, r.natAbs ≤ Research.PvsNP.Tau.l1Norm f := by
  sorry

theorem Research.PvsNP.Tau.slp_l1Norm_le :
    ∀ {τ : ℕ},
      1 ≤ τ → ∀ (P : Research.PvsNP.Tau.SLP τ), Research.PvsNP.Tau.l1Norm P.evalPoly ≤ 2 ^ 2 ^ (τ - 1) := by
  sorry

theorem Research.PvsNP.Tau.slp_intRootCount_l2_reflection :
    ∀ {τ : ℕ} (P : Research.PvsNP.Tau.SLP τ),
      P.evalPoly ≠ 0 → τ * Research.PvsNP.Tau.intRootCount P.evalPoly ≤ 3 * 2 ^ τ := by
  sorry

theorem Research.PvsNP.Tau.slp_intRootCount_l2_reflection_shifted :
    ∀ {τ : ℕ} (P : Research.PvsNP.Tau.SLP τ),
      P.evalPoly ≠ 0 → (τ - P.mulPrefixLen) * Research.PvsNP.Tau.intRootCount P.evalPoly ≤ 3 * 2 ^ (τ - P.mulPrefixLen) := by
  sorry

theorem Research.PvsNP.Tau.slp_addSubCount_le_one_roots :
    ∀ {τ : ℕ} (P : Research.PvsNP.Tau.SLP τ),
      P.addSubCount ≤ 1 → P.evalPoly ≠ 0 → Research.PvsNP.Tau.intRootCount P.evalPoly ≤ 3 := by
  sorry

theorem Research.PvsNP.Tau.slp_addSubCount_le_two_roots :
    ∀ {τ : ℕ} (P : Research.PvsNP.Tau.SLP τ),
      P.addSubCount ≤ 2 → P.evalPoly ≠ 0 → Research.PvsNP.Tau.intRootCount P.evalPoly ≤ 3 := by
  sorry

theorem Research.PvsNP.Tau.addThreeFiveWitness_addSubCount :
    Research.PvsNP.Tau.addThreeFiveWitness.addSubCount = 3 := by
  sorry

theorem Research.PvsNP.Tau.addThreeFiveWitness_five_roots :
    Research.PvsNP.Tau.addThreeFiveWitness.evalPoly ≠ 0 ∧
      5 ≤ Research.PvsNP.Tau.intRootCount Research.PvsNP.Tau.addThreeFiveWitness.evalPoly := by
  sorry

theorem Research.PvsNP.Tau.bautin_taylor_domination_slope :
    ∀ (p q B : ℕ),
      p < q →
        ∀ (vp : ℕ → ℤ),
          ∀ j₀ ≤ B,
            (∀ (m : ℕ), B < m → ↑q * vp m ≥ ↑q * vp j₀ - ↑p * ↑(m - B)) →
              ∀ (m : ℕ),
                B + q * Nat.log 2 (B + 1) / (q - p) < m →
                  2 * ↑m - ↑(Research.PvsNP.Tau.v2Fact m) + vp m > 2 * ↑j₀ - ↑(Research.PvsNP.Tau.v2Fact j₀) + vp j₀ := by
  sorry

theorem Research.PvsNP.Tau.depth4_w3_elimination :
    ∀ {R : Type u_1} [inst : CommRing R]
      [inst_1 : Research.PvsNP.Tau.DiffRing R] (w₁ w₂ w₃ d₁ p₂ q₂ p₃ q₃ : R),
      Research.PvsNP.Tau.der d₁ = 0 →
        Research.PvsNP.Tau.der p₂ = 0 →
          Research.PvsNP.Tau.der q₂ = 0 →
            Research.PvsNP.Tau.der p₃ = 0 →
              Research.PvsNP.Tau.der q₃ = 0 →
                Research.PvsNP.Tau.der w₁ = d₁ * (w₁ * (1 - w₁)) →
                  Research.PvsNP.Tau.der w₂ = (p₂ + q₂ * w₁) * (w₂ * (1 - w₂)) →
                    Research.PvsNP.Tau.der w₃ = (p₃ + q₃ * ((p₂ + q₂ * w₁) * w₂)) * (w₃ * (1 - w₃)) →
                      have α₂ := p₂ + q₂ * w₁;
                      have α₃ := p₃ + q₃ * (α₂ * w₂);
                      have A₃ := d₁ * w₁ + α₂ * w₂;
                      have B₃ := 3 * d₁ * w₁ + α₂ * w₂;
                      have L₃ := [B₃ - α₂ - 3 * d₁, B₃ - α₂ - 2 * d₁, B₃ - α₂ - d₁, B₃ - α₂, A₃, A₃ - d₁];
                      have L₃_4 := List.map (fun φ => φ + α₃ * w₃) L₃;
                      have L₃_a3 := List.map (fun φ => φ + α₃) L₃;
                      (∀ (r t s : R),
                          Research.PvsNP.Tau.der r = 0 →
                            Research.PvsNP.Tau.der t = 0 →
                              Research.PvsNP.Tau.der s = 0 →
                                Research.PvsNP.Tau.applyOps L₃_4 (r + t * w₁ + s * (α₂ * w₂)) =
                                  w₃ * Research.PvsNP.Tau.applyOps L₃_a3 (r + t * w₁ + s * (α₂ * w₂))) ∧
                        Research.PvsNP.Tau.applyOps L₃_4 (α₃ * w₃) =
                          w₃ * (p₃ * Research.PvsNP.Tau.applyOps L₃_a3 1 + q₃ * Research.PvsNP.Tau.applyOps L₃_a3 (α₂ * w₂)) := by
  sorry

theorem Research.PvsNP.Tau.depth3_one_add_w2_pow_order3 :
    ∀ {R : Type u_1} [inst : CommRing R]
      [inst_1 : Research.PvsNP.Tau.DiffRing R] (w₁ w₂ d₁ p₂ q₂ : R) (D : ℕ),
      Research.PvsNP.Tau.der d₁ = 0 →
        Research.PvsNP.Tau.der p₂ = 0 →
          Research.PvsNP.Tau.der q₂ = 0 →
            Research.PvsNP.Tau.der w₁ = d₁ * (w₁ * (1 - w₁)) →
              Research.PvsNP.Tau.der w₂ = (p₂ + q₂ * w₁) * (w₂ * (1 - w₂)) →
                have α₂ := p₂ + q₂ * w₁;
                have φ := -(α₂ * (↑D - (↑D + 1) * w₂));
                have ψ := -(d₁ * (1 - 2 * w₁)) + φ;
                Research.PvsNP.Tau.applyOps [ψ, φ, 0] (1 + w₂ ^ D) = 0 := by
  sorry

theorem Research.PvsNP.Tau.slp_gap_dominance_root_cover :
    ∀ {τ : ℕ} (P : Research.PvsNP.Tau.SLP τ),
      P.evalPoly ≠ 0 →
        ∀ (L : List (Research.PvsNP.Tau.UntappedSeg P)) (hL_ne : L ≠ []) (hord : Research.PvsNP.Tau.SegsOrdered L),
          (∀ (hpos : 0 < L.length), 2 * L[0].a + (Research.PvsNP.Tau.segNextC L ⟨0, hpos⟩ - L[0].b) + 5 ≤ L[0].b - L[0].a) →
            (∀ (r : ℕ) (hr : r + 1 < L.length),
                L[r + 1].a - L[r].b + (Research.PvsNP.Tau.segNextC L ⟨r + 1, hr⟩ - L[r + 1].b) + 3 ≤
                  L[r + 1].b - L[r + 1].a) →
              1 ≤ (Research.PvsNP.Tau.segFormalPoly P L hord ⟨L.length - 1, ⋯⟩).natDegree →
                (∀ (r : Fin L.length), 1 ≤ (Research.PvsNP.Tau.segFormalPoly P L hord r).natDegree) ∧
                  have hq_pos := ⋯;
                  let s0 := L[0];
                  have w0 := P.evalWire ⟨↑(P.gateIn1 s0.a ⋯), ⋯⟩;
                  Research.PvsNP.Tau.intRootSet P.evalPoly ⊆
                    (Finset.univ.biUnion fun r =>
                            Research.PvsNP.Tau.intRootSet (Research.PvsNP.Tau.segFormalPoly P L hord r).leadingCoeff) ∪
                          Research.PvsNP.Tau.intRootSet (w0 - 1) ∪
                        Research.PvsNP.Tau.intRootSet w0 ∪
                      Research.PvsNP.Tau.intRootSet (w0 + 1) := by
  sorry

theorem Research.PvsNP.Tau.slp_well_spaced_mul_bound :
    ∀ {τ : ℕ} (P : Research.PvsNP.Tau.SLP τ),
      P.evalPoly ≠ 0 →
        ∀ (L : List (Research.PvsNP.Tau.UntappedSeg P)) (hws : Research.PvsNP.Tau.WellSpacedSegs P L),
          Research.PvsNP.Tau.intRootCount P.evalPoly ≤ 3 * 2 ^ (L[0].a + Research.PvsNP.Tau.nonSqMulCount P L L.length) := by
  sorry

theorem Research.PvsNP.Tau.slp_well_spaced_add_only_le_three :
    ∀ {τ : ℕ} (P : Research.PvsNP.Tau.SLP τ),
      P.evalPoly ≠ 0 →
        ∀ (L : List (Research.PvsNP.Tau.UntappedSeg P)) (hws : Research.PvsNP.Tau.WellSpacedSegs P L),
          L[0].a = 0 → Research.PvsNP.Tau.nonSqMulCount P L L.length = 0 → Research.PvsNP.Tau.intRootCount P.evalPoly ≤ 3 := by
  sorry

theorem Research.PvsNP.Tau.slp_well_spaced_intRootCount_le :
    ∀ {τ : ℕ} (P : Research.PvsNP.Tau.SLP τ),
      P.evalPoly ≠ 0 →
        ∀ (L : List (Research.PvsNP.Tau.UntappedSeg P)) (hws : Research.PvsNP.Tau.WellSpacedSegs P L),
          L[0].a = 0 → Research.PvsNP.Tau.intRootCount P.evalPoly ≤ 2 ^ (P.nonTopSqCount + 1) := by
  sorry

end