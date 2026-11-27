module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 1386c1c9629d; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   HypercubeUncertainty.Vec
--   HypercubeUncertainty.IsNormalFlat
--   HypercubeUncertainty.walshR
--   HypercubeUncertainty.InPolytope
--   HypercubeUncertainty.IsBent
--   HypercubeUncertainty.W
--   HypercubeUncertainty.HasSign
--   HypercubeUncertainty.bentFlip
--   HypercubeUncertainty.flatInd
--   HypercubeUncertainty.normalFlatFlip
--   HypercubeUncertainty.IsBalanced

theorem HypercubeUncertainty.continuous_dobbertin_recursion :
    ∀ {d : ℕ} (B : HypercubeUncertainty.Vec (2 * d) → ZMod 2)
      (x₀ : HypercubeUncertainty.Vec (2 * d)) (L : HypercubeUncertainty.Vec d →ₗ[ZMod 2] HypercubeUncertainty.Vec (2 * d)),
      HypercubeUncertainty.IsNormalFlat d B x₀ L →
        ∀ (K Δ : ℝ),
          0 ≤ K →
            0 ≤ Δ →
              ∀ (u : HypercubeUncertainty.Vec d → ℝ),
                (∀ (v : HypercubeUncertainty.Vec d), |u v| ≤ K) →
                  ∑ v, u v = 0 →
                    (∀ (α : HypercubeUncertainty.Vec d), α ≠ 0 → |HypercubeUncertainty.walshR u α| ≤ Δ) →
                      ∃ w,
                        HypercubeUncertainty.InPolytope d K Δ w ∧
                          ∑ z, w z ^ 2 = (2 ^ (2 * d) - 2 ^ d) * K ^ 2 + ∑ v, u v ^ 2 := by
  sorry

theorem HypercubeUncertainty.wide_parabola_witness :
    ∀ {k : ℕ} (B : HypercubeUncertainty.Vec (2 * (2 * k)) → ZMod 2)
      (x₀ : HypercubeUncertainty.Vec (2 * (2 * k)))
      (L : HypercubeUncertainty.Vec (2 * k) →ₗ[ZMod 2] HypercubeUncertainty.Vec (2 * (2 * k))),
      HypercubeUncertainty.IsNormalFlat (2 * k) B x₀ L →
        ∀ (h : HypercubeUncertainty.Vec (2 * k) → ZMod 2),
          HypercubeUncertainty.IsBent h →
            HypercubeUncertainty.W h 0 = 2 ^ k →
              ∀ (K Δ : ℝ),
                0 ≤ K →
                  0 ≤ Δ →
                    Δ * (2 ^ k + 1) ≤ 2 ^ (2 * k) * K →
                      ∃ w,
                        HypercubeUncertainty.InPolytope (2 * k) K Δ w ∧
                          ∑ z, w z ^ 2 = (2 ^ (2 * (2 * k)) - 2 ^ (2 * k)) * K ^ 2 + (1 - 1 / 2 ^ (2 * k)) * Δ ^ 2 := by
  sorry

theorem HypercubeUncertainty.universal_bent_ball_l1 :
    ∀ {d : ℕ},
      1 ≤ d →
        ∀ (B : HypercubeUncertainty.Vec (2 * d) → ZMod 2),
          HypercubeUncertainty.IsBent B →
            HypercubeUncertainty.W B 0 = 2 ^ d →
              ∀ (S₀ S₁ : Finset (HypercubeUncertainty.Vec (2 * d))),
                (∀ z ∈ S₀, B z = 0) →
                  (∀ z ∈ S₁, B z = 1) →
                    S₀.card + S₁.card ≤ 2 ^ (d - 1) →
                      ∀ (K Δ : ℝ),
                        0 ≤ K →
                          0 ≤ Δ →
                            ∀ (w : HypercubeUncertainty.Vec (2 * d) → ℝ),
                              HypercubeUncertainty.InPolytope d K Δ w →
                                HypercubeUncertainty.HasSign (HypercubeUncertainty.bentFlip B S₀ S₁) w →
                                  ∑ z, |w z| ≤
                                    (2 ^ (2 * d) - 2 ^ d - 4 * ↑S₁.card / 2 ^ d) * K +
                                      (2 * ↑(S₀.card + S₁.card) * (1 - 1 / 2 ^ d) - 4 * ↑S₁.card / 2 ^ (2 * d)) * Δ := by
  sorry

theorem HypercubeUncertainty.near_bent_l2_delta_zero :
    ∀ {d : ℕ},
      3 ≤ d →
        ∀ (g : HypercubeUncertainty.Vec (2 * d) → ZMod 2),
          (∀ (ω : HypercubeUncertainty.Vec (2 * d)), |HypercubeUncertainty.W g ω| ≤ 2 ^ d + 2) →
            ∀ (K : ℝ),
              0 ≤ K →
                ∀ (w : HypercubeUncertainty.Vec (2 * d) → ℝ),
                  HypercubeUncertainty.InPolytope d K 0 w →
                    HypercubeUncertainty.HasSign g w → ∑ z, w z ^ 2 ≤ (2 ^ (2 * d) - 2 ^ d) * K ^ 2 := by
  sorry

theorem HypercubeUncertainty.bent_single_flip_l2 :
    ∀ {d : ℕ},
      2 ≤ d →
        ∀ (B : HypercubeUncertainty.Vec (2 * d) → ZMod 2),
          HypercubeUncertainty.IsBent B →
            HypercubeUncertainty.W B 0 = 2 ^ d →
              ∀ (x₀ : HypercubeUncertainty.Vec (2 * d)),
                B x₀ = 0 →
                  ∀ (K Δ : ℝ),
                    0 ≤ K →
                      0 ≤ Δ →
                        ∀ (w : HypercubeUncertainty.Vec (2 * d) → ℝ),
                          HypercubeUncertainty.InPolytope d K Δ w →
                            HypercubeUncertainty.HasSign (HypercubeUncertainty.bentFlip B {x₀} ∅) w →
                              ∑ z, w z ^ 2 ≤ (2 ^ (2 * d) - 2 ^ d) * K ^ 2 + 2 * min (K ^ 2) (((1 - 1 / 2 ^ d) * Δ) ^ 2) := by
  sorry

theorem HypercubeUncertainty.universal_normal_flat_l1 :
    ∀ {d : ℕ} (B : HypercubeUncertainty.Vec (2 * d) → ZMod 2)
      (x₀ : HypercubeUncertainty.Vec (2 * d)) (L : HypercubeUncertainty.Vec d →ₗ[ZMod 2] HypercubeUncertainty.Vec (2 * d)),
      HypercubeUncertainty.IsNormalFlat d B x₀ L →
        ∀ (S : Finset (HypercubeUncertainty.Vec d)) (M_F : ℝ),
          0 ≤ M_F →
            (∀ (v : HypercubeUncertainty.Vec d),
                v ≠ 0 → |↑(HypercubeUncertainty.W (HypercubeUncertainty.flatInd S) v)| ≤ M_F) →
              |↑(HypercubeUncertainty.W (HypercubeUncertainty.flatInd S) 0)| + M_F ≤ 2 ^ d →
                ∀ (K Δ : ℝ),
                  0 ≤ K →
                    0 ≤ Δ →
                      ∀ (w : HypercubeUncertainty.Vec (2 * d) → ℝ),
                        HypercubeUncertainty.InPolytope d K Δ w →
                          HypercubeUncertainty.HasSign (HypercubeUncertainty.normalFlatFlip B x₀ L S) w →
                            ∑ z, |w z| ≤ (2 ^ (2 * d) - 2 ^ d) * K + (1 - 1 / 2 ^ d) * M_F * Δ := by
  sorry

theorem HypercubeUncertainty.signed_quadrant_l2 :
    ∀ {d : ℕ},
      1 ≤ d →
        ∀ (g : HypercubeUncertainty.Vec (2 * d) → ZMod 2) (u : HypercubeUncertainty.Vec (2 * d)),
          u ≠ 0 →
            ∀ (G : ℤ),
              |HypercubeUncertainty.W g u| = 2 ^ d + G →
                |HypercubeUncertainty.W g 0| ≤ G →
                  ∀ (K Δ : ℝ),
                    0 ≤ K →
                      0 ≤ Δ →
                        Δ ≤ 2 * K →
                          ∀ (w : HypercubeUncertainty.Vec (2 * d) → ℝ),
                            HypercubeUncertainty.InPolytope d K Δ w →
                              HypercubeUncertainty.HasSign g w → ↑G * K ^ 2 - 1 / 2 * Δ ^ 2 ≤ ∑ z, (K ^ 2 - w z ^ 2) := by
  sorry

theorem HypercubeUncertainty.e2n_minus_3_balanced_elimination :
    ∀ {d : ℕ},
      4 ≤ d →
        ∀ (g : HypercubeUncertainty.Vec (2 * d) → ZMod 2),
          HypercubeUncertainty.IsBalanced g →
            ∀ (w : HypercubeUncertainty.Vec (2 * d) → ℝ),
              HypercubeUncertainty.InPolytope d 8 8 w → HypercubeUncertainty.HasSign g w → 480 ≤ ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem HypercubeUncertainty.e2n_minus_3_normal_flat_elimination :
    ∀ {d : ℕ},
      4 ≤ d →
        ∀ (B : HypercubeUncertainty.Vec (2 * d) → ZMod 2) (x₀ : HypercubeUncertainty.Vec (2 * d))
          (L : HypercubeUncertainty.Vec d →ₗ[ZMod 2] HypercubeUncertainty.Vec (2 * d)),
          HypercubeUncertainty.IsNormalFlat d B x₀ L →
            ∀ (S : Finset (HypercubeUncertainty.Vec d)) (w : HypercubeUncertainty.Vec (2 * d) → ℝ),
              HypercubeUncertainty.InPolytope d 8 8 w →
                HypercubeUncertainty.HasSign (HypercubeUncertainty.normalFlatFlip B x₀ L S) w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem HypercubeUncertainty.balanced_6var_l1_uncertainty :
    ∀ (g : HypercubeUncertainty.Vec 6 → ZMod 2),
      HypercubeUncertainty.IsBalanced g →
        ∀ (K Δ : ℝ),
          0 ≤ K →
            0 ≤ Δ →
              ∀ (w : HypercubeUncertainty.Vec 6 → ℝ),
                HypercubeUncertainty.InPolytope 3 K Δ w → HypercubeUncertainty.HasSign g w → ∑ z, |w z| ≤ 56 * K + 2 * Δ := by
  sorry

theorem HypercubeUncertainty.balanced_6var_l2_delta_zero :
    ∀ (g : HypercubeUncertainty.Vec 6 → ZMod 2),
      HypercubeUncertainty.IsBalanced g →
        ∀ (K : ℝ),
          0 ≤ K →
            ∀ (w : HypercubeUncertainty.Vec 6 → ℝ),
              HypercubeUncertainty.InPolytope 3 K 0 w → HypercubeUncertainty.HasSign g w → ∑ z, w z ^ 2 ≤ 56 * K ^ 2 := by
  sorry

end