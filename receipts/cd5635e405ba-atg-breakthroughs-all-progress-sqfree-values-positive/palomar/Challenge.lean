module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt cd5635e405ba; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ATGBreakthroughs.Path1.sqfreeDensity
--   ATGBreakthroughs.Path1.sqfreeCount
--   ATGBreakthroughs.Path2.IsTernaryLRS
--   ATGBreakthroughs.Path4.evalQ
--   ATGBreakthroughs.Path4.HasPrimitivePrimeDivisor
--   ATGBreakthroughs.Path5.SuperellipticGenus2
--   ATGBreakthroughs.Path6.IsNonWieferich
--   ATGBreakthroughs.Path10.polyRadDeg
--   ATGBreakthroughs.Path11.blockLcm
--   ATGBreakthroughs.Path11.blockDefect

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

theorem ATGBreakthroughs.Path2.ternary_lrs_real_cubic_powerful_finite :
    ∀ (hV : ATGBreakthroughs.ATGTheoremVojtaP2) {K : Type}
      [inst : Field K] [NumberField K] (ι : K →+* ℝ) (σ : K ≃+* K) {c₁ c₂ c₃ : ℤ},
      c₁.natAbs.gcd (c₂.natAbs.gcd c₃.natAbs) = 1 →
        ∀ {u : ℕ → ℤ},
          ATGBreakthroughs.Path2.IsTernaryLRS c₁ c₂ c₃ u →
            u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 →
              ∀ {α₁ α₂ α₃ : K},
                α₁ + α₂ + α₃ = ↑c₁ →
                  α₁ * α₂ + α₂ * α₃ + α₃ * α₁ = -↑c₂ →
                    α₁ * α₂ * α₃ = ↑c₃ →
                      σ α₁ = α₂ →
                        σ α₂ = α₃ →
                          σ α₃ = α₁ →
                            1 < |ι α₁| →
                              |ι α₂| < |ι α₁| →
                                |ι α₃| ≤ |ι α₂| →
                                  0 < |ι α₃| → ∀ (S₀ : Finset ℕ), {n | ATGBreakthroughs.IsSPowerful S₀ (u n)}.Finite := by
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

theorem ATGBreakthroughs.Path6.nonWieferich_primes_infinite :
    ∀ (hA : ATGBreakthroughs.ATGTheoremA) {a : ℕ},
      2 ≤ a → {p | ATGBreakthroughs.Path6.IsNonWieferich a p}.Infinite := by
  sorry

theorem ATGBreakthroughs.Path6.pillai_solutions_finite :
    ∀ (hA : ATGBreakthroughs.ATGTheoremA) {c : ℤ},
      c ≠ 0 →
        {t |
            2 ≤ t.1 ∧
              2 ≤ t.2.1 ∧
                2 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2 ∧ (t.2.2.1 ≠ 2 ∨ t.2.2.2 ≠ 2) ∧ ↑(t.1 ^ t.2.2.1) - ↑(t.2.1 ^ t.2.2.2) = c}.Finite := by
  sorry

theorem ATGBreakthroughs.Path7.brocard_ramanujan_generalized_finite :
    ∀ (hA : ATGBreakthroughs.ATGTheoremA) {A : ℤ},
      A ≠ 0 → {t | 2 ≤ t.2.2 ∧ 2 ≤ t.2.1.natAbs ∧ ↑t.1.factorial + A = t.2.1 ^ t.2.2}.Finite := by
  sorry

theorem ATGBreakthroughs.Path7.fermat_catalan_finite :
    ∀ (hA : ATGBreakthroughs.ATGTheoremA),
      {(A, B, C, p, q, r) |
          2 ≤ A ∧
            2 ≤ B ∧
              2 ≤ C ∧ 2 ≤ p ∧ 2 ≤ q ∧ 2 ≤ r ∧ A.Coprime B ∧ 1 / ↑p + 1 / ↑q + 1 / ↑r < 1 ∧ A ^ p + B ^ q = C ^ r}.Finite := by
  sorry

theorem ATGBreakthroughs.Path8.least_prime_in_ap_erh :
    ∀ (hERH : ATGBreakthroughs.ATGERH_Dirichlet),
      ∃ C_L,
        0 < C_L ∧
          ∀ (q a : ℕ),
            1 ≤ q → a.Coprime q → ∃ p, Nat.Prime p ∧ p % q = a % q ∧ ↑p ≤ C_L * ↑q.totient ^ 2 * Real.log (↑q + 2) ^ 4 := by
  sorry

theorem ATGBreakthroughs.Path9.generalized_hall_effective_bound :
    ∀ (hA : ATGBreakthroughs.ATGTheoremA) {p q : ℕ},
      2 ≤ p →
        2 ≤ q →
          1 / ↑p + 1 / ↑q < 1 →
            ∀ {δ : ℝ},
              0 < δ →
                δ < 1 - 1 / ↑p - 1 / ↑q →
                  ∃ c,
                    0 < c ∧
                      ∀ (x y : ℤ),
                        x ^ p ≠ y ^ q →
                          c * max (↑x.natAbs ^ p) (↑y.natAbs ^ q) ^ (1 - 1 / ↑p - 1 / ↑q - δ) ≤ ↑(x ^ p - y ^ q).natAbs := by
  sorry

theorem ATGBreakthroughs.Path9.thue_mahler_finite :
    ∀ (hB : ATGBreakthroughs.ATGTheoremB_Proj) {f : Polynomial ℤ},
      3 ≤ f.natDegree →
        Squarefree (Polynomial.map (Int.castRingHom ℚ) f) →
          ∀ (S : Finset ℕ),
            {p |
                1 ≤ p.2 ∧
                  p.1.natAbs.Coprime p.2 ∧
                    ATGBreakthroughs.evalHomog f p.1 ↑p.2 ≠ 0 ∧
                      (ATGBreakthroughs.evalHomog f p.1 ↑p.2).natAbs.primeFactors ⊆ S}.Finite := by
  sorry

theorem ATGBreakthroughs.Path10.mason_stothers :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : DecidableEq K] [CharZero K]
      {A B C : Polynomial K},
      A ≠ 0 →
        B ≠ 0 →
          C ≠ 0 →
            A + B = C →
              IsCoprime A B →
                1 ≤ max (max A.natDegree B.natDegree) C.natDegree →
                  max (max A.natDegree B.natDegree) C.natDegree + 1 ≤ ATGBreakthroughs.Path10.polyRadDeg (A * B * C) := by
  sorry

theorem ATGBreakthroughs.Path10.poly_ATG_theoremB :
    ∀ {K : Type u_1} [inst : Field K] [inst_1 : DecidableEq K] [CharZero K]
      {d : ℕ},
      2 ≤ d →
        ∀ (α : Fin d → K),
          Function.Injective α →
            ∀ {A B : Polynomial K},
              A ≠ 0 →
                B ≠ 0 →
                  IsCoprime A B →
                    1 ≤ max A.natDegree B.natDegree →
                      (∀ (i : Fin d), A - Polynomial.C (α i) * B ≠ 0) →
                        (d - 1) * max A.natDegree B.natDegree + 1 ≤
                          ATGBreakthroughs.Path10.polyRadDeg (B * ∏ i, (A - Polynomial.C (α i) * B)) := by
  sorry

theorem ATGBreakthroughs.Path11.erdos677_fixed_k_finite_of_ATG :
    ∀ (hB_aff : ATGBreakthroughs.ATGTheoremB_Affine) {k : ℕ},
      1 ≤ k → {p | p.1 < p.2 ∧ ATGBreakthroughs.Path11.blockLcm p.1 k = ATGBreakthroughs.Path11.blockLcm p.2 k}.Finite := by
  sorry

theorem ATGBreakthroughs.Path12.erdos677_all_lengths_all_defects_nonrational :
    ∀ {k l n₀ m₀ : ℕ},
      2 ≤ k →
        2 ≤ l →
          (k = l → ATGBreakthroughs.Path11.blockDefect n₀ k < ATGBreakthroughs.Path11.blockDefect m₀ l) →
            ∀ {P₁ WP Q₁ WQ : Polynomial ℚ},
              WP ≠ 0 →
                WQ ≠ 0 →
                  IsCoprime P₁ WP →
                    IsCoprime Q₁ WQ →
                      Polynomial.C ↑(ATGBreakthroughs.Path11.blockDefect n₀ k) * WP ^ k *
                            ∏ i ∈ Finset.Icc 1 l, (Q₁ + Polynomial.C ↑i * WQ) =
                          Polynomial.C ↑(ATGBreakthroughs.Path11.blockDefect m₀ l) * WQ ^ l *
                            ∏ i ∈ Finset.Icc 1 k, (P₁ + Polynomial.C ↑i * WP) →
                        P₁.natDegree = 0 ∧ WP.natDegree = 0 ∧ Q₁.natDegree = 0 ∧ WQ.natDegree = 0 := by
  sorry

theorem ATGBreakthroughs.Path12.erdos677_generalized_fixed_lengths_finite_of_ATG :
    ∀
      (hB_aff : ATGBreakthroughs.ATGTheoremB_Affine) {k l : ℕ},
      2 ≤ k →
        2 ≤ l →
          {p | (k = l → p.1 < p.2) ∧ ATGBreakthroughs.Path11.blockLcm p.1 k = ATGBreakthroughs.Path11.blockLcm p.2 l}.Finite := by
  sorry

end