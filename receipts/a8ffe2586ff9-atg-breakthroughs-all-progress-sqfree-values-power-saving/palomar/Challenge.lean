module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a8ffe2586ff9; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ATGBreakthroughs.Path1.sqfreeCount
--   ATGBreakthroughs.Path1.sqfreeDensity
--   ATGBreakthroughs.Path1.range3Exponent
--   ATGBreakthroughs.Path1.sqfreeEulerPartial
--   ATGBreakthroughs.Path4.canonicalHeight
--   ATGBreakthroughs.Path4.evalQ
--   ATGBreakthroughs.Path4.ratHeight
--   ATGBreakthroughs.Path4.iterPoly
--   ATGBreakthroughs.Path4.HasPrimitivePrimeDivisor
--   ATGBreakthroughs.Path5.SuperellipticGenus2
--   ATGBreakthroughs.Path3.hallSzpiroModelConst

theorem ATGBreakthroughs.Path1.sqfree_values_power_saving_asymptotic :
    ∀ (hB : ATGBreakthroughs.ATGTheoremB_Affine)
      {f : Polynomial ℤ},
      Squarefree (Polynomial.map (Int.castRingHom ℚ) f) →
        2 ≤ f.natDegree →
          ∃ X₀ K,
            0 < K ∧
              ∀ (X : ℕ),
                X₀ ≤ X →
                  |↑(ATGBreakthroughs.Path1.sqfreeCount f X) - ATGBreakthroughs.Path1.sqfreeDensity f * ↑X| ≤
                    K * ↑X ^ (1 - ATGBreakthroughs.Path1.range3Exponent hB f.natDegree / 2) := by
  sorry

theorem ATGBreakthroughs.Path1.sqfreeEulerPartial_approx_sqfreeDensity :
    ∀ {f : Polynomial ℤ},
      Squarefree (Polynomial.map (Int.castRingHom ℚ) f) →
        (∃ C_euler,
            0 < C_euler ∧
              ∀ (N : ℕ),
                1 ≤ N →
                  |ATGBreakthroughs.Path1.sqfreeEulerPartial f N - ATGBreakthroughs.Path1.sqfreeDensity f| ≤
                    C_euler / √↑N) ∧
          Filter.Tendsto (ATGBreakthroughs.Path1.sqfreeEulerPartial f) Filter.atTop
            (nhds (ATGBreakthroughs.Path1.sqfreeDensity f)) := by
  sorry

theorem ATGBreakthroughs.Path1.sqfreeDensity_pos_of_no_fixed_sq_divisor :
    ∀ {f : Polynomial ℤ},
      Squarefree (Polynomial.map (Int.castRingHom ℚ) f) →
        (∀ (p : ℕ), Nat.Prime p → ∃ n, ¬↑(p ^ 2) ∣ Polynomial.eval n f) → 0 < ATGBreakthroughs.Path1.sqfreeDensity f := by
  sorry

theorem ATGBreakthroughs.Path1.sqfree_values_positive_density_and_infinite :
    ∀ (hB : ATGBreakthroughs.ATGTheoremB_Affine)
      {f : Polynomial ℤ},
      Squarefree (Polynomial.map (Int.castRingHom ℚ) f) →
        2 ≤ f.natDegree →
          (∀ (p : ℕ), Nat.Prime p → ∃ n, ¬↑(p ^ 2) ∣ Polynomial.eval n f) →
            0 < ATGBreakthroughs.Path1.sqfreeDensity f ∧
              (∃ X₁,
                  ∀ (X : ℕ),
                    X₁ ≤ X → ATGBreakthroughs.Path1.sqfreeDensity f / 2 * ↑X ≤ ↑(ATGBreakthroughs.Path1.sqfreeCount f X)) ∧
                {n | Squarefree (Polynomial.eval (↑n) f).natAbs}.Infinite := by
  sorry

theorem ATGBreakthroughs.Path4.canonicalHeight_properties :
    ∀ {f : Polynomial ℤ},
      2 ≤ f.natDegree →
        (∀ (x : ℚ), 0 ≤ ATGBreakthroughs.Path4.canonicalHeight f x) ∧
          (∀ (x : ℚ),
              ATGBreakthroughs.Path4.canonicalHeight f (ATGBreakthroughs.Path4.evalQ f x) =
                ↑f.natDegree * ATGBreakthroughs.Path4.canonicalHeight f x) ∧
            ∃ C₁, 0 ≤ C₁ ∧ ∀ (x : ℚ), |ATGBreakthroughs.Path4.ratHeight x - ATGBreakthroughs.Path4.canonicalHeight f x| ≤ C₁ := by
  sorry

theorem ATGBreakthroughs.Path4.canonicalHeight_uniform_floor :
    ∀ {f : Polynomial ℤ},
      2 ≤ f.natDegree →
        ∃ C₁ M,
          0 ≤ C₁ ∧
            (∀ (x : ℚ), |ATGBreakthroughs.Path4.ratHeight x - ATGBreakthroughs.Path4.canonicalHeight f x| ≤ C₁) ∧
              ∀ (a : ℚ),
                (∀ (i j : ℕ), i < j → (ATGBreakthroughs.Path4.evalQ f)^[i] a ≠ (ATGBreakthroughs.Path4.evalQ f)^[j] a) →
                  (↑f.natDegree ^ M)⁻¹ ≤ ATGBreakthroughs.Path4.canonicalHeight f a := by
  sorry

theorem ATGBreakthroughs.Path4.exists_sqfree_kernel_iter3 :
    ∀ {f : Polynomial ℤ},
      2 ≤ f.natDegree →
        Polynomial.eval 0 f ≠ 0 →
          Polynomial.eval 0 (f.comp f) ≠ 0 →
            ∃ L G₃ H₃,
              1 ≤ L ∧
                Polynomial.C ↑L * ATGBreakthroughs.Path4.iterPoly f 3 = G₃ * H₃ ∧
                  Squarefree (Polynomial.map (Int.castRingHom ℚ) G₃) ∧
                    f.natDegree ^ 2 ≤ G₃.natDegree ∧
                      ∀ (x : ℚ),
                        ATGBreakthroughs.Path4.evalQ G₃ x = 0 ↔
                          ATGBreakthroughs.Path4.evalQ (ATGBreakthroughs.Path4.iterPoly f 3) x = 0 := by
  sorry

theorem ATGBreakthroughs.Path4.dynamical_zsigmondy_poly_uniform :
    ∀ (hB : ATGBreakthroughs.ATGTheoremB_Proj) {f : Polynomial ℤ},
      2 ≤ f.natDegree →
        Polynomial.eval 0 f ≠ 0 →
          Polynomial.eval 0 (f.comp f) ≠ 0 →
            Polynomial.eval 0 (f.comp (f.comp f)) ≠ 0 →
              ∃ N_eff,
                ∀ (a : ℚ),
                  (∀ (i j : ℕ), i < j → (ATGBreakthroughs.Path4.evalQ f)^[i] a ≠ (ATGBreakthroughs.Path4.evalQ f)^[j] a) →
                    ∀ (n : ℕ),
                      N_eff < n →
                        (ATGBreakthroughs.Path4.evalQ f)^[n] a ≠ 0 ∧ ATGBreakthroughs.Path4.HasPrimitivePrimeDivisor f a n := by
  sorry

theorem ATGBreakthroughs.Path4.dynamical_zsigmondy_unicritical_uniform :
    ∀ (hB : ATGBreakthroughs.ATGTheoremB_Proj) {d : ℕ},
      2 ≤ d →
        ∀ {c : ℤ},
          c ≠ 0 →
            c ≠ -1 →
              have f := Polynomial.X ^ d + Polynomial.C c;
              ∃ N_eff,
                ∀ (a : ℚ),
                  (∀ (i j : ℕ), i < j → (ATGBreakthroughs.Path4.evalQ f)^[i] a ≠ (ATGBreakthroughs.Path4.evalQ f)^[j] a) →
                    ∀ (n : ℕ),
                      N_eff < n →
                        (ATGBreakthroughs.Path4.evalQ f)^[n] a ≠ 0 ∧ ATGBreakthroughs.Path4.HasPrimitivePrimeDivisor f a n := by
  sorry

theorem ATGBreakthroughs.Path5.superelliptic_uniform_height_bound :
    ∀ (hB : ATGBreakthroughs.ATGTheoremB_Proj)
      {f : Polynomial ℤ} {d m : ℕ},
      f.natDegree = d →
        Squarefree (Polynomial.map (Int.castRingHom ℚ) f) →
          ATGBreakthroughs.Path5.SuperellipticGenus2 d m →
            ∀ {a u : ℤ} {b v : ℕ},
              1 ≤ b →
                1 ≤ v →
                  a.natAbs.Coprime b →
                    u.natAbs.Coprime v →
                      ATGBreakthroughs.evalHomog f a ↑b ≠ 0 →
                        u ^ m * ↑b ^ d = ↑v ^ m * ATGBreakthroughs.evalHomog f a ↑b →
                          Real.log (max ↑a.natAbs ↑b) ≤
                            6 *
                              (hB.C d (1 / 6) * (1 + ATGBreakthroughs.polyCoeffHeight f) +
                                  3 * ATGBreakthroughs.polyCoeffHeight f +
                                Real.log (↑d + 1)) := by
  sorry

theorem ATGBreakthroughs.Path5.superelliptic_solutions_finite :
    ∀ (hB : ATGBreakthroughs.ATGTheoremB_Proj) {f : Polynomial ℤ},
      2 ≤ f.natDegree →
        Squarefree (Polynomial.map (Int.castRingHom ℚ) f) →
          {t |
              ATGBreakthroughs.Path5.SuperellipticGenus2 f.natDegree t.2.2 ∧
                t.2.1 ≠ 0 ∧
                  t.2.1 ≠ 1 ∧
                    t.2.1 ≠ -1 ∧ t.2.1 ^ t.2.2 = Polynomial.eval t.1 (Polynomial.map (Int.castRingHom ℚ) f)}.Finite := by
  sorry

theorem ATGBreakthroughs.Path5.rational_lebesgue_nagell_finite :
    ∀ (hB : ATGBreakthroughs.ATGTheoremB_Proj) {c : ℤ},
      c ≠ 0 → {t | 5 ≤ t.2.2 ∧ t.2.1 ≠ 0 ∧ t.2.1 ≠ 1 ∧ t.2.1 ≠ -1 ∧ t.2.1 ^ t.2.2 = t.1 ^ 2 + ↑c}.Finite := by
  sorry

theorem ATGBreakthroughs.Path5.rational_erdos_selfridge_finite :
    ∀ (hB : ATGBreakthroughs.ATGTheoremB_Proj) {k : ℕ},
      2 ≤ k →
        {t |
            ATGBreakthroughs.Path5.SuperellipticGenus2 k t.2.2 ∧
              t.2.1 ≠ 0 ∧ t.2.1 ≠ 1 ∧ t.2.1 ≠ -1 ∧ t.2.1 ^ t.2.2 = ∏ j ∈ Finset.range k, (t.1 + ↑j)}.Finite := by
  sorry

theorem ATGBreakthroughs.Path3.eds_fixed_curve_powerful_finite :
    ∀ (hC : ATGBreakthroughs.ATGTheoremC_Elliptic)
      {E : ATGBreakthroughs.WeierstrassModel}, E.disc ≠ 0 → {Q | ATGBreakthroughs.IsPowerful Q.B}.Finite := by
  sorry

theorem ATGBreakthroughs.Path3.weierstrass_modelHeight_le_log_disc_from_ATG_A :
    ∀ (hA : ATGBreakthroughs.ATGTheoremA)
      {E : ATGBreakthroughs.WeierstrassModel},
      E.disc ≠ 0 → E.modelHeight ≤ ATGBreakthroughs.Path3.hallSzpiroModelConst hA * max 1 (Real.log ↑E.disc.natAbs) := by
  sorry

theorem ATGBreakthroughs.Path2.galois_nonresonance_real_cubic :
    ∀ {K : Type u_1} [inst : Field K] (ι : K →+* ℝ) (σ : K ≃+* K)
      {α₁ α₂ α₃ : K},
      σ α₁ = α₂ →
        σ α₂ = α₃ →
          σ α₃ = α₁ →
            |ι α₂| < |ι α₁| →
              |ι α₃| ≤ |ι α₂| →
                0 < |ι α₃| →
                  ∀ {e₁ e₂ e₃ : ℤ},
                    e₁ + e₂ + e₃ = 0 → |ι α₁| ^ e₁ * |ι α₂| ^ e₂ * |ι α₃| ^ e₃ = 1 → e₁ = 0 ∧ e₂ = 0 ∧ e₃ = 0 := by
  sorry

end