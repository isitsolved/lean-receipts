module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 37abb6ce8cd3; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   HypercubeUncertainty2.Vec
--   HypercubeUncertainty2.IsBalanced
--   HypercubeUncertainty2.InPolytope
--   HypercubeUncertainty2.HasSign
--   HypercubeUncertainty2.IsNormalFlat
--   HypercubeUncertainty2.sgnR
--   HypercubeUncertainty2.W
--   HypercubeUncertainty2.flatInd
--   HypercubeUncertainty2.IsBent

theorem HypercubeUncertainty2.balanced_6var_exact_parabola :
    ∀ (g : HypercubeUncertainty2.Vec 6 → ZMod 2),
      HypercubeUncertainty2.IsBalanced g →
        ∀ (K Δ : ℝ),
          0 ≤ K →
            0 ≤ Δ →
              ∀ (w : HypercubeUncertainty2.Vec 6 → ℝ),
                HypercubeUncertainty2.InPolytope 3 K Δ w →
                  HypercubeUncertainty2.HasSign g w → ∑ z, w z ^ 2 ≤ 56 * K ^ 2 + 7 / 8 * Δ ^ 2 := by
  sorry

theorem HypercubeUncertainty2.e9_all_balanced_elimination :
    ∀ (g : HypercubeUncertainty2.Vec 6 → ZMod 2),
      HypercubeUncertainty2.IsBalanced g →
        ∀ (w : HypercubeUncertainty2.Vec 6 → ℝ),
          HypercubeUncertainty2.InPolytope 3 8 8 w → HypercubeUncertainty2.HasSign g w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem HypercubeUncertainty2.normal_flat_parseval_l2 :
    ∀ {d : ℕ},
      1 ≤ d →
        ∀ (B : HypercubeUncertainty2.Vec (2 * d) → ZMod 2) (x₀ : HypercubeUncertainty2.Vec (2 * d))
          (L : HypercubeUncertainty2.Vec d →ₗ[ZMod 2] HypercubeUncertainty2.Vec (2 * d)),
          HypercubeUncertainty2.IsNormalFlat d B x₀ L →
            ∀ (K Δ : ℝ),
              0 ≤ K →
                0 ≤ Δ →
                  ∀ (w : HypercubeUncertainty2.Vec (2 * d) → ℝ),
                    HypercubeUncertainty2.InPolytope d K Δ w →
                      (∀ (z : HypercubeUncertainty2.Vec (2 * d)),
                          (∀ (v : HypercubeUncertainty2.Vec d), z ≠ x₀ + L v) →
                            0 ≤ HypercubeUncertainty2.sgnR (B z) * w z) →
                        have F_set := Finset.image (fun v => x₀ + L v) Finset.univ;
                        have R := ∑ z ∈ Finset.univ \ F_set, (K - HypercubeUncertainty2.sgnR (B z) * w z);
                        0 ≤ R ∧
                          ∑ v, w (x₀ + L v) ^ 2 ≤ (1 - 1 / 2 ^ d) * Δ ^ 2 + 2 * Δ / 2 ^ d * R + 2 / 2 ^ d * R ^ 2 ∧
                            ∑ z, w z ^ 2 ≤
                              (2 ^ (2 * d) - 2 ^ d) * K ^ 2 + (1 - 1 / 2 ^ d) * Δ ^ 2 -
                                R * (K - 2 * Δ / 2 ^ d - 2 * R / 2 ^ d) := by
  sorry

theorem HypercubeUncertainty2.normal_flat_AF_linear_bound :
    ∀ {d : ℕ},
      1 ≤ d →
        ∀ (B : HypercubeUncertainty2.Vec (2 * d) → ZMod 2) (x₀ : HypercubeUncertainty2.Vec (2 * d))
          (L : HypercubeUncertainty2.Vec d →ₗ[ZMod 2] HypercubeUncertainty2.Vec (2 * d)),
          HypercubeUncertainty2.IsNormalFlat d B x₀ L →
            ∀ (S : Finset (HypercubeUncertainty2.Vec d)) (M : ℕ),
              (∀ (v : HypercubeUncertainty2.Vec d),
                  v ≠ 0 → |HypercubeUncertainty2.W (HypercubeUncertainty2.flatInd S) v| ≤ ↑M) →
                ∀ (K Δ : ℝ),
                  0 ≤ K →
                    0 ≤ Δ →
                      ∀ (w : HypercubeUncertainty2.Vec (2 * d) → ℝ),
                        HypercubeUncertainty2.InPolytope d K Δ w →
                          HypercubeUncertainty2.HasSign (fun z => B z + if ∃ v ∈ S, x₀ + L v = z then 1 else 0) w →
                            have F_set := Finset.image (fun v => x₀ + L v) Finset.univ;
                            have R := ∑ z ∈ Finset.univ \ F_set, (K - HypercubeUncertainty2.sgnR (B z) * w z);
                            have γ := |↑(HypercubeUncertainty2.W (HypercubeUncertainty2.flatInd S) 0)| / 2 ^ d + ↑M / 2 ^ d;
                            ∑ v, |w (x₀ + L v)| ≤ (1 - 1 / 2 ^ d) * ↑M * Δ + γ * R := by
  sorry

theorem HypercubeUncertainty2.normal_flat_exact_parabola_l2 :
    ∀ {d : ℕ},
      1 ≤ d →
        ∀ (B : HypercubeUncertainty2.Vec (2 * d) → ZMod 2) (x₀ : HypercubeUncertainty2.Vec (2 * d))
          (L : HypercubeUncertainty2.Vec d →ₗ[ZMod 2] HypercubeUncertainty2.Vec (2 * d)),
          HypercubeUncertainty2.IsNormalFlat d B x₀ L →
            ∀ (S : Finset (HypercubeUncertainty2.Vec d)) (M : ℕ),
              (∀ (v : HypercubeUncertainty2.Vec d),
                  v ≠ 0 → |HypercubeUncertainty2.W (HypercubeUncertainty2.flatInd S) v| ≤ ↑M) →
                ∀ (K Δ : ℝ),
                  0 ≤ K →
                    0 ≤ Δ →
                      |↑(HypercubeUncertainty2.W (HypercubeUncertainty2.flatInd S) 0)| / 2 ^ d + ↑M / 2 ^ d < 1 →
                        ((1 - 1 / 2 ^ d) * ↑M +
                                  (1 -
                                    (|↑(HypercubeUncertainty2.W (HypercubeUncertainty2.flatInd S) 0)| / 2 ^ d +
                                      ↑M / 2 ^ d))) *
                                K *
                              Δ ≤
                            (1 - 1 / 2 ^ d) * Δ ^ 2 +
                              (1 -
                                    (|↑(HypercubeUncertainty2.W (HypercubeUncertainty2.flatInd S) 0)| / 2 ^ d +
                                      ↑M / 2 ^ d)) *
                                  (2 ^ d / 2) *
                                K ^ 2 →
                          ∀ (w : HypercubeUncertainty2.Vec (2 * d) → ℝ),
                            HypercubeUncertainty2.InPolytope d K Δ w →
                              HypercubeUncertainty2.HasSign (fun z => B z + if ∃ v ∈ S, x₀ + L v = z then 1 else 0) w →
                                ∑ z, w z ^ 2 ≤ (2 ^ (2 * d) - 2 ^ d) * K ^ 2 + (1 - 1 / 2 ^ d) * Δ ^ 2 := by
  sorry

theorem HypercubeUncertainty2.bent_on_flat_exact_parabola_all_delta :
    ∀ {k : ℕ},
      3 ≤ k →
        ∀ (B : HypercubeUncertainty2.Vec (2 * (2 * k)) → ZMod 2) (x₀ : HypercubeUncertainty2.Vec (2 * (2 * k)))
          (L : HypercubeUncertainty2.Vec (2 * k) →ₗ[ZMod 2] HypercubeUncertainty2.Vec (2 * (2 * k))),
          HypercubeUncertainty2.IsNormalFlat (2 * k) B x₀ L →
            ∀ (h : HypercubeUncertainty2.Vec (2 * k) → ZMod 2),
              HypercubeUncertainty2.IsBent h →
                ∀ (K Δ : ℝ),
                  0 ≤ K →
                    0 ≤ Δ →
                      ∀ (w : HypercubeUncertainty2.Vec (2 * (2 * k)) → ℝ),
                        HypercubeUncertainty2.InPolytope (2 * k) K Δ w →
                          HypercubeUncertainty2.HasSign (fun z => B z + if ∃ v ∈ {u | h u = 1}, x₀ + L v = z then 1 else 0)
                              w →
                            ∑ z, w z ^ 2 ≤ (2 ^ (2 * (2 * k)) - 2 ^ (2 * k)) * K ^ 2 + (1 - 1 / 2 ^ (2 * k)) * Δ ^ 2 := by
  sorry

end