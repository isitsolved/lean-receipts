module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 536b6fe70fb3; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   NLB12Unrestricted.AlgDegLe
--   NLB12Unrestricted.EvenOnFlats
--   NLB12Unrestricted.Q_B
--   NLB12Unrestricted.sM
--   NLB12Unrestricted.R3_B
--   NLB12Unrestricted.uOf

theorem NLB12Unrestricted.ax_pow_two_dvd_wt :
    ∀ {m d r : ℕ},
      1 ≤ d → r * d < m → ∀ (f : E9Elimination.Vec m → ZMod 2), NLB12Unrestricted.AlgDegLe d f → 2 ^ r ∣ E9Elimination.wt f := by
  sorry

theorem NLB12Unrestricted.balanced_ax_nonlinearity_bound :
    ∀ {n : ℕ},
      4 ≤ n →
        ∀ (f : E9Elimination.Vec (2 * n) → ZMod 2),
          E9Elimination.IsBalanced f → NLB12Unrestricted.AlgDegLe (n - 1) f → ∃ ω, 2 ^ n + 16 ≤ |E9Elimination.W f ω| := by
  sorry

theorem NLB12Unrestricted.balanced_12var_deg5_distH_bound :
    ∀ (f : E9Elimination.Vec 12 → ZMod 2),
      E9Elimination.IsBalanced f →
        NLB12Unrestricted.AlgDegLe 5 f → ∃ ω c, (E9Elimination.distH f fun x => ω ⬝ᵥ x + c) ≤ 2008 := by
  sorry

theorem NLB12Unrestricted.wt_ge_of_even_on_flats :
    ∀ (m d : ℕ),
      1 ≤ d →
        d ≤ m →
          ∀ (h : E9Elimination.Vec m → ZMod 2),
            NLB12Unrestricted.EvenOnFlats d h → (∃ x, h x = 1) → 2 ^ (m - d + 1) ≤ E9Elimination.wt h := by
  sorry

theorem NLB12Unrestricted.ternary_half_spectrum_deficit :
    ∀ {n : ℕ},
      2 ≤ n →
        ∀ (u : E9Elimination.Vec (2 * n - 1) → ℤ),
          (∀ (x : E9Elimination.Vec (2 * n - 1)), u x = -1 ∨ u x = 0 ∨ u x = 1) →
            E9Elimination.walsh u 0 = 0 →
              (∀ (a : E9Elimination.Vec (2 * n - 1)), |E9Elimination.walsh u a| ≤ 2 ^ (n - 1)) →
                2 ^ (n - 1) ≤ 2 ^ (2 * n - 2) - ↑{x | u x ≠ 0}.card ∧
                  ((¬∀ (a : E9Elimination.Vec (2 * n - 1)), 2 ^ (n - 1) ∣ E9Elimination.walsh u a) →
                    3 * 2 ^ (n - 2) + 1 ≤ 2 ^ (2 * n - 2) - ↑{x | u x ≠ 0}.card) := by
  sorry

theorem NLB12Unrestricted.caseB_subspace_deficit :
    ∀ {n r : ℕ},
      2 ≤ n →
        1 ≤ r →
          r ≤ n →
            ∀ (f : E9Elimination.Vec (2 * n) → ZMod 2),
              E9Elimination.IsBalanced f →
                ∀ (L : E9Elimination.Vec (2 * n - r) →ₗ[ZMod 2] E9Elimination.Vec (2 * n)),
                  Function.Injective ⇑L →
                    (∀ (u : E9Elimination.Vec (2 * n - r)), |E9Elimination.W f (L u)| ≤ 2 ^ n) →
                      2 ^ (n - r + 1) * 2 ^ (2 * n) ≤ ∑ u, (2 ^ (2 * n) - E9Elimination.W f (L u) ^ 2) := by
  sorry

theorem NLB12Unrestricted.caseB_mod32_phase_correlation :
    ∀ {n : ℕ},
      4 ≤ n →
        ∀ (f : E9Elimination.Vec (2 * n) → ZMod 2),
          (∀ (ω : E9Elimination.Vec (2 * n)), 8 ∣ E9Elimination.W f ω) →
            (∀ (ω : E9Elimination.Vec (2 * n)), |E9Elimination.W f ω| ≤ 2 ^ n + 8) →
              ∑ ω with NLB12Unrestricted.Q_B f ω = 0, (2 ^ (2 * n) - E9Elimination.W f ω ^ 2) +
                  64 * ↑(E9Elimination.wt (NLB12Unrestricted.Q_B f)) ≤
                16 *
                  ∑ ω with NLB12Unrestricted.Q_B f ω = 1,
                    E9Elimination.W f ω * NLB12Unrestricted.sM n * E9Elimination.sgn (NLB12Unrestricted.R3_B f ω) := by
  sorry

theorem NLB12Unrestricted.caseB_Q_zero_impossible :
    ∀ {n : ℕ},
      4 ≤ n →
        ∀ (f : E9Elimination.Vec (2 * n) → ZMod 2),
          E9Elimination.IsBalanced f →
            (∀ (ω : E9Elimination.Vec (2 * n)), 16 ∣ E9Elimination.W f ω) →
              (∀ (ω : E9Elimination.Vec (2 * n)), |E9Elimination.W f ω| ≤ 2 ^ n + 8) → False := by
  sorry

theorem NLB12Unrestricted.caseB_linearQ_quadR3_low_rank_impossible :
    ∀ {n r_q : ℕ},
      4 ≤ n →
        ∀ (f : E9Elimination.Vec (2 * n) → ZMod 2),
          E9Elimination.IsBalanced f →
            (∀ (ω : E9Elimination.Vec (2 * n)), 8 ∣ E9Elimination.W f ω) →
              (∀ (ω : E9Elimination.Vec (2 * n)), |E9Elimination.W f ω| ≤ 2 ^ n + 8) →
                ∀ (e_lin : (E9Elimination.Vec (2 * n - 1) × ZMod 2) ≃ₗ[ZMod 2] E9Elimination.Vec (2 * n)),
                  (∀ (a : E9Elimination.Vec (2 * n - 1)) (c : ZMod 2), NLB12Unrestricted.Q_B f (e_lin (a, c)) = c) →
                    ∑ y, |E9Elimination.W (fun a => NLB12Unrestricted.R3_B f (e_lin (a, 1))) y| ≤ 2 ^ (2 * n - 1 + r_q) →
                      8 * 2 ^ r_q < 2 ^ (n - 1) + 16 → False := by
  sorry

theorem NLB12Unrestricted.caseB_linearQ_nonplateaued_r3_12var_impossible :
    ∀ {n r_q : ℕ},
      4 ≤ n →
        ∀ (f : E9Elimination.Vec (2 * n) → ZMod 2),
          E9Elimination.IsBalanced f →
            (∀ (ω : E9Elimination.Vec (2 * n)), 8 ∣ E9Elimination.W f ω) →
              (∀ (ω : E9Elimination.Vec (2 * n)), |E9Elimination.W f ω| ≤ 2 ^ n + 8) →
                ∀ (e_lin : (E9Elimination.Vec (2 * n - 1) × ZMod 2) ≃ₗ[ZMod 2] E9Elimination.Vec (2 * n)),
                  (∀ (a : E9Elimination.Vec (2 * n - 1)) (c : ZMod 2), NLB12Unrestricted.Q_B f (e_lin (a, c)) = c) →
                    ∑ y, |E9Elimination.W (fun a => NLB12Unrestricted.R3_B f (e_lin (a, 1))) y| ≤ 2 ^ (2 * n - 1 + r_q) →
                      (¬∀ (a : E9Elimination.Vec (2 * n - 1)), 2 ^ n ∣ E9Elimination.W f (e_lin (a, 0))) →
                        8 * 2 ^ r_q < 3 * 2 ^ (n - 2) + 17 → False := by
  sorry

theorem NLB12Unrestricted.caseB_linearQ_nonzero_R3_0_impossible :
    ∀ {n r_q : ℕ},
      5 ≤ n →
        r_q ≤ n - 2 →
          ∀ (f : E9Elimination.Vec (2 * n) → ZMod 2),
            E9Elimination.IsBalanced f →
              (∀ (ω : E9Elimination.Vec (2 * n)), 8 ∣ E9Elimination.W f ω) →
                (∀ (ω : E9Elimination.Vec (2 * n)), |E9Elimination.W f ω| ≤ 2 ^ n + 8) →
                  ∀ (e_lin : (E9Elimination.Vec (2 * n - 1) × ZMod 2) ≃ₗ[ZMod 2] E9Elimination.Vec (2 * n)),
                    (∀ (a : E9Elimination.Vec (2 * n - 1)) (c : ZMod 2), NLB12Unrestricted.Q_B f (e_lin (a, c)) = c) →
                      (E9Elimination.IsQuadratic fun a => NLB12Unrestricted.R3_B f (e_lin (a, 0))) →
                        (∃ a, NLB12Unrestricted.R3_B f (e_lin (a, 0)) = 1) →
                          ∑ y, |E9Elimination.W (fun a => NLB12Unrestricted.R3_B f (e_lin (a, 1))) y| ≤
                              2 ^ (2 * n - 1 + r_q) →
                            False := by
  sorry

theorem NLB12Unrestricted.caseB_affineR3_low_rankQ_impossible :
    ∀ {n r : ℕ},
      4 ≤ n →
        ∀ (f : E9Elimination.Vec (2 * n) → ZMod 2),
          E9Elimination.IsBalanced f →
            (∀ (ω : E9Elimination.Vec (2 * n)), 8 ∣ E9Elimination.W f ω) →
              (∀ (ω : E9Elimination.Vec (2 * n)), |E9Elimination.W f ω| ≤ 2 ^ n + 8) →
                ∀ (α : E9Elimination.Vec (2 * n)) (c : ZMod 2),
                  (∀ (ω : E9Elimination.Vec (2 * n)),
                      NLB12Unrestricted.Q_B f ω = 1 → NLB12Unrestricted.R3_B f ω = α ⬝ᵥ ω + c) →
                    2 * r ≤ 2 * n →
                      ∀
                        (e0 :
                          (E9Elimination.Vec r × E9Elimination.Vec r × E9Elimination.Vec (2 * n - 2 * r)) ≃ₗ[ZMod 2]
                            E9Elimination.Vec (2 * n))
                        (αQ βQ : E9Elimination.Vec r) (γQ : E9Elimination.Vec (2 * n - 2 * r)),
                        (∀ (x y : E9Elimination.Vec r) (z : E9Elimination.Vec (2 * n - 2 * r)),
                            NLB12Unrestricted.Q_B f (e0 (x, y, z)) = x ⬝ᵥ y + αQ ⬝ᵥ x + βQ ⬝ᵥ y + γQ ⬝ᵥ z) →
                          r ≤ 1 ∨ r = 2 ∧ 6 ≤ n → False := by
  sorry

theorem NLB12Unrestricted.caseA_Q_zero_impossible :
    ∀ {n : ℕ},
      4 ≤ n →
        ∀ (f₂ : E9Elimination.Vec (2 * n - 1 + 1) → ZMod 2),
          E9Elimination.IsBalanced f₂ →
            (∀ (ω : E9Elimination.Vec (2 * n - 1 + 1)), |E9Elimination.W f₂ ω| ≤ 2 ^ n + 8) →
              (∀ (a : E9Elimination.Vec (2 * n - 1)),
                  16 ∣ E9Elimination.W f₂ ((E9Elimination.snocEquiv (2 * n - 1)) (a, 0))) →
                (∀ (a : E9Elimination.Vec (2 * n - 1)),
                    16 ∣ E9Elimination.W f₂ ((E9Elimination.snocEquiv (2 * n - 1)) (a, 1)) - 4) →
                  False := by
  sorry

theorem NLB12Unrestricted.caseA_linearQ_flat_impossible :
    ∀ {n : ℕ},
      5 ≤ n →
        ∀ (f₂ : E9Elimination.Vec (2 * n - 1 + 1) → ZMod 2),
          E9Elimination.IsBalanced f₂ →
            (∀ (ω : E9Elimination.Vec (2 * n - 1 + 1)), |E9Elimination.W f₂ ω| ≤ 2 ^ n + 8) →
              ∀ (x₀ : E9Elimination.Vec (2 * n - 1))
                (L : E9Elimination.Vec (2 * (n - 1)) →ₗ[ZMod 2] E9Elimination.Vec (2 * n - 1)),
                Function.Injective ⇑L →
                  (∀ (y : E9Elimination.Vec (2 * n - 1)), NLB12Unrestricted.uOf✝ f₂ y ≠ 0 ↔ ∃ t, y = x₀ + L t) → False := by
  sorry

theorem NLB12Unrestricted.caseA_linearQ_mod32_low_rank_impossible :
    ∀ {n r_3 : ℕ},
      4 ≤ n →
        ∀ (f₂ : E9Elimination.Vec (2 * n - 1 + 1) → ZMod 2),
          E9Elimination.IsBalanced f₂ →
            (∀ (ω : E9Elimination.Vec (2 * n - 1 + 1)), |E9Elimination.W f₂ ω| ≤ 2 ^ n + 8) →
              ∀ (s : E9Elimination.Vec (2 * n - 1)),
                (∀ (a : E9Elimination.Vec (2 * n - 1)),
                    16 ∣ E9Elimination.W f₂ ((E9Elimination.snocEquiv (2 * n - 1)) (a, 0)) - 8 * ↑(a ⬝ᵥ s).val) →
                  (∀ (a : E9Elimination.Vec (2 * n - 1)),
                      16 ∣ E9Elimination.W f₂ ((E9Elimination.snocEquiv (2 * n - 1)) (a, 1)) - 4 - 8 * ↑(a ⬝ᵥ s).val) →
                    ∀ (e_s : (E9Elimination.Vec (2 * n - 2) × ZMod 2) ≃ₗ[ZMod 2] E9Elimination.Vec (2 * n - 1)),
                      (∀ (b : E9Elimination.Vec (2 * n - 2)) (d : ZMod 2), e_s (b, d) ⬝ᵥ s = d) →
                        ∑ y,
                              |E9Elimination.W
                                  (fun b =>
                                    ↑((E9Elimination.W f₂ ((E9Elimination.snocEquiv (2 * n - 1)) (e_s (b, 1), 0)) / 8 - 1) /
                                        2))
                                  y| ≤
                            2 ^ (2 * n - 2 + r_3) →
                          16 * 2 ^ r_3 < 2 ^ (n - 1) + 16 → False := by
  sorry

theorem NLB12Unrestricted.lift_g10_to_balanced_nl2012 :
    ∀ (g : E9Elimination.Vec 10 → ZMod 2),
      (∀ (a : E9Elimination.Vec 5), |E9Elimination.W g ((E9Elimination.splitTwoMulEquiv 5).symm (a, 0))| ≤ 4) →
        (∀ (a b : E9Elimination.Vec 5), b ≠ 0 → |E9Elimination.W g ((E9Elimination.splitTwoMulEquiv 5).symm (a, b))| ≤ 36) →
          ∃ f, E9Elimination.IsBalanced f ∧ ∀ (ω : E9Elimination.Vec 12), |E9Elimination.W f ω| ≤ 72 := by
  sorry

end