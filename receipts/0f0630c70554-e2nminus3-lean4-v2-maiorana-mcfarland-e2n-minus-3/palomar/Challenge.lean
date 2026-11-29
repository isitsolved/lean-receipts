module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 0f0630c70554; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   E2nMinus3.inAffineFlat
--   E2nMinus3.vecRight
--   E2nMinus3.maioranaMcFarland

theorem E2nMinus3.maiorana_mcfarland_E2n_minus_3_nonlinearity_ub :
    ∀ {n : ℕ},
      6 ≤ n →
        ∀ (π : E9Elimination.Vec n → E9Elimination.Vec n),
          Function.Bijective π →
            ∀ (h : E9Elimination.Vec n → ZMod 2) (y₀ : E9Elimination.Vec n)
              (LY : E9Elimination.Vec (n - 3) →ₗ[ZMod 2] E9Elimination.Vec n),
              Function.Injective ⇑LY →
                ∀ (a₀ : E9Elimination.Vec n) (LX : E9Elimination.Vec (n - 3) →ₗ[ZMod 2] E9Elimination.Vec n),
                  Function.Injective ⇑LX →
                    (∀ (y : E9Elimination.Vec n), E2nMinus3.inAffineFlat y₀ LY y ↔ E2nMinus3.inAffineFlat a₀ LX (π y)) →
                      ∀ (f : E9Elimination.Vec (2 * n) → ZMod 2),
                        E9Elimination.IsBalanced f →
                          (∀ (z : E9Elimination.Vec (2 * n)),
                              ¬E2nMinus3.inAffineFlat y₀ LY (E2nMinus3.vecRight z) →
                                f z = E2nMinus3.maioranaMcFarland π h z) →
                            ∃ ω c, (E9Elimination.distH f fun z => ω ⬝ᵥ z + c) ≤ 2 ^ (2 * n - 1) - 2 ^ (n - 1) - 6 := by
  sorry

theorem E2nMinus3.maiorana_mcfarland_E2n_minus_3_walsh_lb :
    ∀ {n : ℕ},
      6 ≤ n →
        ∀ (π : E9Elimination.Vec n → E9Elimination.Vec n),
          Function.Bijective π →
            ∀ (h : E9Elimination.Vec n → ZMod 2) (y₀ : E9Elimination.Vec n)
              (LY : E9Elimination.Vec (n - 3) →ₗ[ZMod 2] E9Elimination.Vec n),
              Function.Injective ⇑LY →
                ∀ (a₀ : E9Elimination.Vec n) (LX : E9Elimination.Vec (n - 3) →ₗ[ZMod 2] E9Elimination.Vec n),
                  Function.Injective ⇑LX →
                    (∀ (y : E9Elimination.Vec n), E2nMinus3.inAffineFlat y₀ LY y ↔ E2nMinus3.inAffineFlat a₀ LX (π y)) →
                      ∀ (f : E9Elimination.Vec (2 * n) → ZMod 2),
                        E9Elimination.IsBalanced f →
                          (∀ (z : E9Elimination.Vec (2 * n)),
                              ¬E2nMinus3.inAffineFlat y₀ LY (E2nMinus3.vecRight z) →
                                f z = E2nMinus3.maioranaMcFarland π h z) →
                            ∃ ω, 2 ^ n + 12 ≤ |E9Elimination.W f ω| := by
  sorry

theorem E2nMinus3.maiorana_mcfarland_E9_dobbertin_12var :
    ∀ (π : E9Elimination.Vec 6 → E9Elimination.Vec 6),
      Function.Bijective π →
        ∀ (h : E9Elimination.Vec 6 → ZMod 2) (y₀ : E9Elimination.Vec 6)
          (LY : E9Elimination.Vec 3 →ₗ[ZMod 2] E9Elimination.Vec 6),
          Function.Injective ⇑LY →
            ∀ (a₀ : E9Elimination.Vec 6) (LX : E9Elimination.Vec 3 →ₗ[ZMod 2] E9Elimination.Vec 6),
              Function.Injective ⇑LX →
                (∀ (y : E9Elimination.Vec 6), E2nMinus3.inAffineFlat y₀ LY y ↔ E2nMinus3.inAffineFlat a₀ LX (π y)) →
                  ∀ (f : E9Elimination.Vec 12 → ZMod 2),
                    E9Elimination.IsBalanced f →
                      (∀ (z : E9Elimination.Vec 12),
                          ¬E2nMinus3.inAffineFlat y₀ LY (E2nMinus3.vecRight z) → f z = E2nMinus3.maioranaMcFarland π h z) →
                        ∃ ω c, (E9Elimination.distH f fun z => ω ⬝ᵥ z + c) ≤ 2010 := by
  sorry

theorem E2nMinus3.maiorana_mcfarland_affine_pi_E2n_minus_3 :
    ∀ {n : ℕ},
      6 ≤ n →
        ∀ (A : E9Elimination.Vec n ≃ₗ[ZMod 2] E9Elimination.Vec n) (c₀ : E9Elimination.Vec n)
          (h : E9Elimination.Vec n → ZMod 2) (y₀ : E9Elimination.Vec n)
          (LY : E9Elimination.Vec (n - 3) →ₗ[ZMod 2] E9Elimination.Vec n),
          Function.Injective ⇑LY →
            ∀ (f : E9Elimination.Vec (2 * n) → ZMod 2),
              E9Elimination.IsBalanced f →
                (∀ (z : E9Elimination.Vec (2 * n)),
                    ¬E2nMinus3.inAffineFlat y₀ LY (E2nMinus3.vecRight z) →
                      f z = E2nMinus3.maioranaMcFarland (fun y => A y + c₀) h z) →
                  ∃ ω c, (E9Elimination.distH f fun z => ω ⬝ᵥ z + c) ≤ 2 ^ (2 * n - 1) - 2 ^ (n - 1) - 6 := by
  sorry

theorem E2nMinus3.maiorana_mcfarland_flat_reduction :
    ∀ {n d : ℕ},
      d < n →
        ∀ (π : E9Elimination.Vec n → E9Elimination.Vec n),
          Function.Bijective π →
            ∀ (h : E9Elimination.Vec n → ZMod 2) (y₀ : E9Elimination.Vec n)
              (LY : E9Elimination.Vec d →ₗ[ZMod 2] E9Elimination.Vec n),
              Function.Injective ⇑LY →
                ∀ (a₀ : E9Elimination.Vec n) (LX : E9Elimination.Vec d →ₗ[ZMod 2] E9Elimination.Vec n),
                  Function.Injective ⇑LX →
                    (∀ (y : E9Elimination.Vec n), E2nMinus3.inAffineFlat y₀ LY y ↔ E2nMinus3.inAffineFlat a₀ LX (π y)) →
                      ∀ (f : E9Elimination.Vec (2 * n) → ZMod 2),
                        E9Elimination.IsBalanced f →
                          (∀ (z : E9Elimination.Vec (2 * n)),
                              ¬E2nMinus3.inAffineFlat y₀ LY (E2nMinus3.vecRight z) →
                                f z = E2nMinus3.maioranaMcFarland π h z) →
                            ∀ (Δ : ℤ),
                              0 ≤ Δ →
                                Δ < 2 ^ n →
                                  (∀ (ω : E9Elimination.Vec (2 * n)), |E9Elimination.W f ω| ≤ 2 ^ n + Δ) →
                                    ∃ w,
                                      E9Elimination.InPolytope d (2 ^ (n - d)) (↑Δ) w ∧
                                        E9Elimination.IsEvenInt w ∧
                                          ∑ z, ((2 ^ (n - d)) ^ 2 - w z ^ 2) ≤ (2 ^ (n - d) - 1) * ↑Δ ^ 2 := by
  sorry

theorem E2nMinus3.maioranaMcFarland_isBent :
    ∀ {n : ℕ} (π : E9Elimination.Vec n → E9Elimination.Vec n),
      Function.Bijective π → ∀ (h : E9Elimination.Vec n → ZMod 2), E9Elimination.IsBent (E2nMinus3.maioranaMcFarland π h) := by
  sorry

theorem E2nMinus3.e2n_minus_3_real_complete :
    ∀ {d : ℕ},
      4 ≤ d → ∀ (w : E9Elimination.Vec (2 * d) → ℝ), E9Elimination.InPolytope d 8 8 w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E2nMinus3.e2n_minus_3_real_complete_l2 :
    ∀ {d : ℕ},
      4 ≤ d →
        ∀ (w : E9Elimination.Vec (2 * d) → ℝ), E9Elimination.InPolytope d 8 8 w → ∑ z, w z ^ 2 < 64 * 2 ^ (2 * d) - 448 := by
  sorry

theorem E2nMinus3.e2n_minus_3_all_dimensions_complete :
    ∀ {d : ℕ},
      3 ≤ d →
        ∀ (w : E9Elimination.Vec (2 * d) → ℝ),
          E9Elimination.InPolytope d 8 8 w → E9Elimination.IsEvenInt w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E2nMinus3.e2n_minus_3_all_dimensions_l2 :
    ∀ {d : ℕ},
      3 ≤ d →
        ∀ (w : E9Elimination.Vec (2 * d) → ℝ),
          E9Elimination.InPolytope d 8 8 w → E9Elimination.IsEvenInt w → ∑ z, w z ^ 2 < 64 * 2 ^ (2 * d) - 448 := by
  sorry

theorem E2nMinus3.bessel_l2_deficit_contradiction :
    ∀ {d : ℕ},
      4 ≤ d →
        ∀ (g : E9Elimination.Vec (2 * d) → ZMod 2) (w : E9Elimination.Vec (2 * d) → ℝ),
          E9Elimination.InPolytope d 8 8 w →
            E9Elimination.HasSign g w →
              ∀ (Hhat : E9Elimination.Vec (2 * d) → ℝ),
                0 ≤ (∑ ω, Hhat ω * ↑(E9Elimination.W g ω)) / 2 ^ (2 * d) →
                  0 ≤
                      8 * ((∑ ω, Hhat ω * ↑(E9Elimination.W g ω)) / 2 ^ (2 * d)) -
                          (8 * 2 ^ d + 8) / 2 ^ (2 * d) * ∑ ω ∈ Finset.univ.erase 0, |Hhat ω| -
                        56 * ((∑ ω, Hhat ω * ↑(E9Elimination.W g ω)) / 2 ^ (2 * d)) / 2 ^ (2 * d) →
                    (448 - 3136 / 2 ^ (2 * d)) *
                          ((∑ ω, Hhat ω ^ 2) / 2 ^ (2 * d) -
                            ((∑ ω, Hhat ω * ↑(E9Elimination.W g ω)) / 2 ^ (2 * d)) ^ 2 / 2 ^ (2 * d)) <
                        (8 * ((∑ ω, Hhat ω * ↑(E9Elimination.W g ω)) / 2 ^ (2 * d)) -
                              (8 * 2 ^ d + 8) / 2 ^ (2 * d) * ∑ ω ∈ Finset.univ.erase 0, |Hhat ω| -
                            56 * ((∑ ω, Hhat ω * ↑(E9Elimination.W g ω)) / 2 ^ (2 * d)) / 2 ^ (2 * d)) ^
                          2 →
                      448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E2nMinus3.e2n_minus_3_subcase_Ib_complete :
    ∀ {d : ℕ},
      4 ≤ d →
        ∀ (g : E9Elimination.Vec (2 * d) → ZMod 2),
          (∀ (ω : E9Elimination.Vec (2 * d)), 8 ∣ E9Elimination.W g ω - 4) →
            |E9Elimination.W g 0| = 4 →
              (∀ (ω : E9Elimination.Vec (2 * d)), |E9Elimination.W g ω| ≤ 2 ^ d + 4) →
                ∀ (w : E9Elimination.Vec (2 * d) → ℝ),
                  E9Elimination.InPolytope d 8 8 w → E9Elimination.HasSign g w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E2nMinus3.e2n_minus_3_class_IIb_r_ge_3 :
    ∀ {d : ℕ},
      4 ≤ d →
        ∀ (g : E9Elimination.Vec (2 * d) → ZMod 2) (σ : ZMod 2),
          (∀ (ω : E9Elimination.Vec (2 * d)),
              E9Elimination.W g ω = E9Elimination.W (fun z => g z + if z = 0 then 1 else 0) ω - 2 * E9Elimination.sgn σ) →
            (∀ (ω : E9Elimination.Vec (2 * d)), 8 ∣ E9Elimination.W (fun z => g z + if z = 0 then 1 else 0) ω - 4) →
              E9Elimination.W (fun z => g z + if z = 0 then 1 else 0) 0 = 4 →
                (∀ (ω : E9Elimination.Vec (2 * d)),
                    |E9Elimination.W (fun z => g z + if z = 0 then 1 else 0) ω| ≤ 2 ^ d + 4) →
                  ∀ (r : ℕ),
                    3 ≤ r →
                      r ≤ d →
                        |E9Elimination.W (fun ω => ↑((E9Elimination.W (fun z => g z + if z = 0 then 1 else 0) ω - 4) / 8))
                                0| ≤
                            2 ^ (2 * d - r) →
                          ∀ (w : E9Elimination.Vec (2 * d) → ℝ),
                            E9Elimination.InPolytope d 8 8 w → E9Elimination.HasSign g w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E2nMinus3.e2n_minus_3_class_IIb_complete :
    ∀ {d : ℕ},
      4 ≤ d →
        ∀ (g : E9Elimination.Vec (2 * d) → ZMod 2) (x₀ : E9Elimination.Vec (2 * d)),
          (∀ (ω : E9Elimination.Vec (2 * d)), 8 ∣ E9Elimination.W (fun z => g z + if z = x₀ then 1 else 0) ω - 4) →
            |E9Elimination.W (fun z => g z + if z = x₀ then 1 else 0) 0| = 4 →
              (∀ (ω : E9Elimination.Vec (2 * d)),
                  |E9Elimination.W (fun z => g z + if z = x₀ then 1 else 0) ω| ≤ 2 ^ d + 4) →
                ∀ (w : E9Elimination.Vec (2 * d) → ℝ),
                  E9Elimination.InPolytope d 8 8 w → E9Elimination.HasSign g w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E2nMinus3.e2n_minus_3_class_IIa_d_ge_5 :
    ∀ {d : ℕ},
      5 ≤ d →
        ∀ (g : E9Elimination.Vec (2 * d) → ZMod 2),
          (fun z => g z + if z = 0 then 1 else 0) 0 = 0 →
            (∀ (ω : E9Elimination.Vec (2 * d)), 8 ∣ E9Elimination.W (fun z => g z + if z = 0 then 1 else 0) ω) →
              |E9Elimination.W g 0| = 2 ∨ |E9Elimination.W g 0| = 6 →
                (∀ (ω : E9Elimination.Vec (2 * d)), |E9Elimination.W g ω| ≤ 2 ^ d + 6) →
                  ∀ (w : E9Elimination.Vec (2 * d) → ℝ),
                    E9Elimination.InPolytope d 8 8 w → E9Elimination.HasSign g w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E2nMinus3.e2n_minus_3_class_IIa_complete :
    ∀ {d : ℕ},
      4 ≤ d →
        ∀ (g : E9Elimination.Vec (2 * d) → ZMod 2) (x₀ : E9Elimination.Vec (2 * d)),
          (∀ (ω : E9Elimination.Vec (2 * d)), 8 ∣ E9Elimination.W (fun z => g z + if z = x₀ then 1 else 0) ω) →
            |E9Elimination.W g 0| = 2 ∨ |E9Elimination.W g 0| = 6 →
              (∀ (ω : E9Elimination.Vec (2 * d)), |E9Elimination.W g ω| ≤ 2 ^ d + 6) →
                ∀ (w : E9Elimination.Vec (2 * d) → ℝ),
                  E9Elimination.InPolytope d 8 8 w → E9Elimination.HasSign g w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

end