module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 9d09c845fe4e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Research.PvsNP.Tau.SLP
--   Research.PvsNP.Tau.CanonicalPowerCircuit
--   Research.PvsNP.Tau.intRootCount
--   Research.PvsNP.Tau.NonlinearPowerSpine
--   Research.PvsNP.Tau.spineRootBound
--   Research.PvsNP.Tau.OddLinearSpine
--   Research.PvsNP.Tau.EqualExpPowerCircuit
--   Research.PvsNP.Tau.DiffRing
--   Research.PvsNP.Tau.der
--   Research.PvsNP.Tau.derIter
--   Research.PvsNP.Tau.applyOps
--   Research.PvsNP.Tau.v2Fact

theorem Research.PvsNP.Tau.slp_pure_squaring_collapse_deg :
    ∀ {τ : ℕ} (P : Research.PvsNP.Tau.SLP τ),
      P.evalPoly.natDegree ^ 7 ≤ 2 ^ (7 * τ - 2 * P.nonTopSqCount) := by
  sorry

theorem Research.PvsNP.Tau.canonicalPowerCircuit_root_mem_three :
    ∀ {k : ℕ} (C : Research.PvsNP.Tau.CanonicalPowerCircuit k)
      (x : ℤ), C.eval x = 0 → x = -1 ∨ x = 0 ∨ x = 1 := by
  sorry

theorem Research.PvsNP.Tau.rojas_bug1_counterexample :
    have x := 2;
    have y := 1;
    y - x + 1 = 0 ∧ x ^ 2 - 3 * y - 1 = 0 ∧ -1 * -3 - 1 * (2 * x) ≠ 0 ∧ 0 < 1 ∧ 0 < 2 := by
  sorry

theorem Research.PvsNP.Tau.rojas_bug2_counterexample :
    have y1 := 2;
    have y2 := 2;
    y2 - 2 * y1 + 2 = 0 ∧
      4 * y1 ^ 2 - 6 * y2 - 4 = 0 ∧
        -2 * -6 - 1 * (8 * y1) ≠ 0 ∧ ∀ (s1 s2 : ℕ), 1 ≤ s1 → 1 ≤ s2 → min 1 s2 < 1 + s1 ∧ min 2 (1 + s2) < 2 + 2 * s1 := by
  sorry

theorem Research.PvsNP.Tau.real_roots_pow_add_le :
    ∀ (u v : Polynomial ℝ) (M N : ℕ),
      1 ≤ M →
        1 ≤ N →
          ∀ (s : ℝ),
            s = 1 ∨ s = -1 →
              u ^ M + Polynomial.C s * v ^ N ≠ 0 →
                (u ^ M + Polynomial.C s * v ^ N).roots.toFinset.card ≤ 2 * (u.natDegree + v.natDegree) := by
  sorry

theorem Research.PvsNP.Tau.int_roots_pow_add_le :
    ∀ (u v : Polynomial ℤ) (M N : ℕ),
      1 ≤ M →
        1 ≤ N →
          ∀ (s : ℤ),
            s = 1 ∨ s = -1 →
              u ^ M + Polynomial.C s * v ^ N ≠ 0 →
                Research.PvsNP.Tau.intRootCount (u ^ M + Polynomial.C s * v ^ N) ≤ 2 * (u.natDegree + v.natDegree) := by
  sorry

theorem Research.PvsNP.Tau.one_add_block_preimage_le_six :
    ∀ (c0 c t : ℝ) (p q r : ℕ),
      1 ≤ q →
        Polynomial.C c0 * Polynomial.X ^ p * (Polynomial.X ^ q + Polynomial.C c) ^ r - Polynomial.C t ≠ 0 →
          (Polynomial.C c0 * Polynomial.X ^ p * (Polynomial.X ^ q + Polynomial.C c) ^ r -
                    Polynomial.C t).roots.toFinset.card ≤
            6 := by
  sorry

theorem Research.PvsNP.Tau.nonlinearPowerSpine_intRootCount_le :
    ∀ (k : ℕ),
      1 ≤ k →
        ∀ (S : Research.PvsNP.Tau.NonlinearPowerSpine k),
          Research.PvsNP.Tau.intRootCount S.evalPoly ≤ Research.PvsNP.Tau.spineRootBound k := by
  sorry

theorem Research.PvsNP.Tau.oddLinearSpine_intRootCount_le_three :
    ∀ {k : ℕ},
      1 ≤ k → ∀ (S : Research.PvsNP.Tau.OddLinearSpine k), Research.PvsNP.Tau.intRootCount S.evalPoly ≤ 3 := by
  sorry

theorem Research.PvsNP.Tau.equalExpCanonicalPowerCircuit_root_mem_five :
    ∀ {r : ℕ}
      (C : Research.PvsNP.Tau.EqualExpPowerCircuit r) (x : ℤ), C.eval x = 0 → x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by
  sorry

theorem Research.PvsNP.Tau.slp_intRootCount_o_two_pow :
    ∀ {τ : ℕ} (P : Research.PvsNP.Tau.SLP τ),
      P.evalPoly ≠ 0 → τ * Research.PvsNP.Tau.intRootCount P.evalPoly ^ 28 ≤ 2 ^ 40 * 2 ^ (28 * τ) := by
  sorry

theorem Research.PvsNP.Tau.triangular_monic_lift :
    ∀ {R : Type u_1} [inst : CommRing R]
      [inst_1 : Research.PvsNP.Tau.DiffRing R] (α w : R),
      Research.PvsNP.Tau.der w = α * (w * (1 - w)) →
        ∀ (N : ℕ) (a : Fin N → R),
          Research.PvsNP.Tau.derIter N α = ∑ j, a j * Research.PvsNP.Tau.derIter (↑j) α →
            ∃ b, Research.PvsNP.Tau.derIter (N + 1) w = ∑ j, b j * Research.PvsNP.Tau.derIter (↑j + 1) w := by
  sorry

theorem Research.PvsNP.Tau.parallel_logistic_monic_ode :
    ∀ {R : Type u_1} [inst : CommRing R]
      [inst_1 : Research.PvsNP.Tau.DiffRing R] (m : ℕ) (w d : Fin m → R),
      (∀ (r : Fin m), Research.PvsNP.Tau.der (d r) = 0) →
        (∀ (r : Fin m), Research.PvsNP.Tau.der (w r) = d r * (w r * (1 - w r))) →
          ∃ Q,
            ∀ (c₀ : R),
              Research.PvsNP.Tau.der c₀ = 0 →
                ∀ (c : Fin m → R),
                  (∀ (r : Fin m), Research.PvsNP.Tau.der (c r) = 0) →
                    Research.PvsNP.Tau.derIter (2 ^ m) (c₀ + ∑ r, c r * w r) =
                      ∑ j, Q j * Research.PvsNP.Tau.derIter (↑j) (c₀ + ∑ r, c r * w r) := by
  sorry

theorem Research.PvsNP.Tau.depth3_universal_monic_ode :
    ∀ {R : Type u_1} [inst : CommRing R]
      [inst_1 : Research.PvsNP.Tau.DiffRing R] (w₁ w₂ d₁ p q : R),
      Research.PvsNP.Tau.der d₁ = 0 →
        Research.PvsNP.Tau.der p = 0 →
          Research.PvsNP.Tau.der q = 0 →
            Research.PvsNP.Tau.der w₁ = d₁ * (w₁ * (1 - w₁)) →
              Research.PvsNP.Tau.der w₂ = (p + q * w₁) * (w₂ * (1 - w₂)) →
                ∃ Q,
                  ∀ (r t s : R),
                    Research.PvsNP.Tau.der r = 0 →
                      Research.PvsNP.Tau.der t = 0 →
                        Research.PvsNP.Tau.der s = 0 →
                          Research.PvsNP.Tau.derIter 6 (r + t * w₁ + s * ((p + q * w₁) * w₂)) =
                            ∑ j, Q j * Research.PvsNP.Tau.derIter (↑j) (r + t * w₁ + s * ((p + q * w₁) * w₂)) := by
  sorry

theorem Research.PvsNP.Tau.depth4_F3_order6_annihilator :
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
                      have A₄ := d₁ * w₁ + α₂ * w₂ + α₃ * w₃;
                      have B₄ := 3 * d₁ * w₁ + α₂ * w₂ + α₃ * w₃;
                      have L6 :=
                        [B₄ - α₃ - α₂ - 3 * d₁, B₄ - α₃ - α₂ - 2 * d₁, B₄ - α₃ - α₂ - d₁, B₄ - α₃ - α₂, A₄ - α₃,
                          A₄ - α₃ - d₁];
                      Research.PvsNP.Tau.applyOps L6 (α₃ * w₃) = 0 := by
  sorry

theorem Research.PvsNP.Tau.bautin_taylor_domination :
    ∀ (d₀ B : ℕ) (vp : ℕ → ℤ),
      ∀ j₀ ≤ B,
        (∀ (m : ℕ), B < m → vp m ≥ vp j₀ - ↑(m - B) * ↑d₀) →
          ∀ (m : ℕ),
            B + Nat.log 2 (B + 1) < m →
              (↑d₀ + 2) * ↑m - ↑(Research.PvsNP.Tau.v2Fact m) + vp m >
                (↑d₀ + 2) * ↑j₀ - ↑(Research.PvsNP.Tau.v2Fact j₀) + vp j₀ := by
  sorry

end