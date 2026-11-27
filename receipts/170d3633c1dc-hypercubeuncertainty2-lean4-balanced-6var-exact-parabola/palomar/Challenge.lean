module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 170d3633c1dc; check that it elaborates and says exactly what you mean. -/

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
--   HypercubeUncertainty2.wt
--   HypercubeUncertainty2.IsQuadratic
--   HypercubeUncertainty2.sgn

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

theorem HypercubeUncertainty2.bent_on_flat_d4_exact_parabola :
    ∀ (B : HypercubeUncertainty2.Vec 8 → ZMod 2)
      (x₀ : HypercubeUncertainty2.Vec 8) (L : HypercubeUncertainty2.Vec 4 →ₗ[ZMod 2] HypercubeUncertainty2.Vec 8),
      HypercubeUncertainty2.IsNormalFlat 4 B x₀ L →
        ∀ (h : HypercubeUncertainty2.Vec 4 → ZMod 2),
          HypercubeUncertainty2.IsBent h →
            ∀ (K Δ : ℝ),
              0 ≤ K →
                0 ≤ Δ →
                  Δ ≤ 4 / 3 * K →
                    ∀ (w : HypercubeUncertainty2.Vec 8 → ℝ),
                      HypercubeUncertainty2.InPolytope 4 K Δ w →
                        HypercubeUncertainty2.HasSign (fun z => B z + if ∃ v ∈ {u | h u = 1}, x₀ + L v = z then 1 else 0)
                            w →
                          ∑ z, w z ^ 2 ≤ 240 * K ^ 2 + 15 / 16 * Δ ^ 2 := by
  sorry

theorem HypercubeUncertainty2.even_weight_walsh_dichotomy :
    ∀ {n : ℕ},
      4 ≤ n →
        ∀ (g : HypercubeUncertainty2.Vec (2 * n) → ZMod 2),
          Even (HypercubeUncertainty2.wt g) →
            (∀ (ω : HypercubeUncertainty2.Vec (2 * n)), |HypercubeUncertainty2.W g ω| ≤ 2 ^ n + 4) →
              (∃ ω₀, |HypercubeUncertainty2.W g ω₀| ≤ 4) →
                ∀ (ω : HypercubeUncertainty2.Vec (2 * n)), 8 ∣ HypercubeUncertainty2.W g ω - 4 := by
  sorry

theorem HypercubeUncertainty2.subcase_Ib_quadratic_rank_ge_two :
    ∀ {d : ℕ},
      4 ≤ d →
        ∀ (g : HypercubeUncertainty2.Vec (2 * d) → ZMod 2),
          (∀ (ω : HypercubeUncertainty2.Vec (2 * d)), 8 ∣ HypercubeUncertainty2.W g ω - 4) →
            (∀ (ω : HypercubeUncertainty2.Vec (2 * d)), |HypercubeUncertainty2.W g ω| ≤ 2 ^ d + 4) →
              HypercubeUncertainty2.W g 0 = 4 →
                have Q := fun ω => ↑((HypercubeUncertainty2.W g ω - 4) / 8);
                HypercubeUncertainty2.IsQuadratic Q ∧
                  Q 0 = 0 ∧
                    ∃ r,
                      2 ≤ r ∧
                        r ≤ d ∧
                          (∀ (z : HypercubeUncertainty2.Vec (2 * d)), |HypercubeUncertainty2.W Q z| ≤ 2 ^ (2 * d - r)) ∧
                            ∑ z, |HypercubeUncertainty2.W Q z| = 2 ^ (2 * d + r) ∧
                              ∑ ω, HypercubeUncertainty2.sgn (Q ω) * HypercubeUncertainty2.W g ω ≥
                                2 * 2 ^ (2 * d) + 2 ^ (2 * d - 3) := by
  sorry

theorem HypercubeUncertainty2.subcase_Ib_quadratic_dual_l1 :
    ∀ {d : ℕ},
      4 ≤ d →
        ∀ (g : HypercubeUncertainty2.Vec (2 * d) → ZMod 2),
          (∀ (ω : HypercubeUncertainty2.Vec (2 * d)), 8 ∣ HypercubeUncertainty2.W g ω - 4) →
            (∀ (ω : HypercubeUncertainty2.Vec (2 * d)), |HypercubeUncertainty2.W g ω| ≤ 2 ^ d + 4) →
              HypercubeUncertainty2.W g 0 = 4 →
                ∀ r ≤ d,
                  (∀ (z : HypercubeUncertainty2.Vec (2 * d)),
                      |HypercubeUncertainty2.W (fun ω => ↑((HypercubeUncertainty2.W g ω - 4) / 8)) z| ≤ 2 ^ (2 * d - r)) →
                    ∀ (K Δ : ℝ),
                      0 ≤ K →
                        0 ≤ Δ →
                          ∀ (w : HypercubeUncertainty2.Vec (2 * d) → ℝ),
                            HypercubeUncertainty2.InPolytope d K Δ w →
                              HypercubeUncertainty2.HasSign g w →
                                have Q := fun ω => ↑((HypercubeUncertainty2.W g ω - 4) / 8);
                                have Sy := ↑(∑ ω, HypercubeUncertainty2.sgn (Q ω) * HypercubeUncertainty2.W g ω);
                                have α := 2 ^ r / (2 ^ r + 2 ^ d - 4);
                                ∑ z, |w z| ≤
                                  (2 ^ (2 * d) - α * (4 * 2 ^ d + 1 - 4 * Sy / 2 ^ (2 * d))) * K +
                                    α * (2 ^ d - 4 + (Sy - 2 ^ d) / 2 ^ (2 * d)) * Δ := by
  sorry

theorem HypercubeUncertainty2.e2n_minus_3_subcase_Ib_elimination :
    ∀ {d : ℕ},
      4 ≤ d →
        ∀ (g : HypercubeUncertainty2.Vec (2 * d) → ZMod 2),
          (∀ (ω : HypercubeUncertainty2.Vec (2 * d)), 8 ∣ HypercubeUncertainty2.W g ω - 4) →
            (∀ (ω : HypercubeUncertainty2.Vec (2 * d)), |HypercubeUncertainty2.W g ω| ≤ 2 ^ d + 4) →
              HypercubeUncertainty2.W g 0 = 4 →
                ∀ (r : ℕ),
                  2 ≤ r →
                    d = 4 ∧ r = 2 ∨ 5 ≤ d ∧ r ≤ d - 1 →
                      (∀ (z : HypercubeUncertainty2.Vec (2 * d)),
                          |HypercubeUncertainty2.W (fun ω => ↑((HypercubeUncertainty2.W g ω - 4) / 8)) z| ≤
                            2 ^ (2 * d - r)) →
                        ∑ z, |HypercubeUncertainty2.W (fun ω => ↑((HypercubeUncertainty2.W g ω - 4) / 8)) z| =
                            2 ^ (2 * d + r) →
                          ∀ (w : HypercubeUncertainty2.Vec (2 * d) → ℝ),
                            HypercubeUncertainty2.InPolytope d 8 8 w →
                              HypercubeUncertainty2.HasSign g w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem HypercubeUncertainty2.odd_weight_canonical_flip :
    ∀ {d : ℕ},
      2 ≤ d →
        ∀ (g : HypercubeUncertainty2.Vec (2 * d) → ZMod 2),
          Odd (HypercubeUncertainty2.wt g) →
            ∃ x₀ c₀,
              (∀ (ω : HypercubeUncertainty2.Vec (2 * d)),
                  8 ∣ HypercubeUncertainty2.W g ω - 2 * HypercubeUncertainty2.sgn (ω ⬝ᵥ x₀ + c₀)) ∧
                have g' := fun z => g z + if z = x₀ then 1 else 0;
                (∀ (ω : HypercubeUncertainty2.Vec (2 * d)), 8 ∣ HypercubeUncertainty2.W g' ω) ∨
                  (∀ (ω : HypercubeUncertainty2.Vec (2 * d)), 8 ∣ HypercubeUncertainty2.W g' ω - 4) ∧
                    ((3 ≤ d ∧
                        (|HypercubeUncertainty2.W g 0| = 2 ∨ |HypercubeUncertainty2.W g 0| = 6) ∧
                          ∀ (ω : HypercubeUncertainty2.Vec (2 * d)), |HypercubeUncertainty2.W g ω| ≤ 2 ^ d + 6) →
                      |HypercubeUncertainty2.W g' 0| = 4 ∧
                        ∀ (ω : HypercubeUncertainty2.Vec (2 * d)), |HypercubeUncertainty2.W g' ω| ≤ 2 ^ d + 4) := by
  sorry

theorem HypercubeUncertainty2.single_flip_dual_transfer :
    ∀ {m : ℕ} (g : HypercubeUncertainty2.Vec m → ZMod 2)
      (x₀ : HypercubeUncertainty2.Vec m) (h : HypercubeUncertainty2.Vec m → ℝ),
      have g' := fun z => g z + if z = x₀ then 1 else 0;
      ∑ z, |HypercubeUncertainty2.sgnR (g z) - h z| ≤ ∑ z, |HypercubeUncertainty2.sgnR (g' z) - h z| + 2 := by
  sorry

theorem HypercubeUncertainty2.e2n_minus_3_case_IIb_elimination :
    ∀ {d : ℕ},
      5 ≤ d →
        ∀ (g : HypercubeUncertainty2.Vec (2 * d) → ZMod 2) (x₀ : HypercubeUncertainty2.Vec (2 * d)),
          (∀ (ω : HypercubeUncertainty2.Vec (2 * d)),
              8 ∣ HypercubeUncertainty2.W (fun z => g z + if z = x₀ then 1 else 0) ω - 4) →
            (∀ (ω : HypercubeUncertainty2.Vec (2 * d)),
                |HypercubeUncertainty2.W (fun z => g z + if z = x₀ then 1 else 0) ω| ≤ 2 ^ d + 4) →
              HypercubeUncertainty2.W (fun z => g z + if z = x₀ then 1 else 0) 0 = 4 →
                ∀ (r : ℕ),
                  2 ≤ r →
                    d = 5 ∧ r ≤ 3 ∨ 6 ≤ d ∧ r ≤ d - 1 →
                      (∀ (z : HypercubeUncertainty2.Vec (2 * d)),
                          |HypercubeUncertainty2.W
                                (fun ω => ↑((HypercubeUncertainty2.W (fun z => g z + if z = x₀ then 1 else 0) ω - 4) / 8))
                                z| ≤
                            2 ^ (2 * d - r)) →
                        ∑ z,
                              |HypercubeUncertainty2.W
                                  (fun ω => ↑((HypercubeUncertainty2.W (fun z => g z + if z = x₀ then 1 else 0) ω - 4) / 8))
                                  z| =
                            2 ^ (2 * d + r) →
                          ∀ (w : HypercubeUncertainty2.Vec (2 * d) → ℝ),
                            HypercubeUncertainty2.InPolytope d 8 8 w →
                              HypercubeUncertainty2.HasSign g w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

end