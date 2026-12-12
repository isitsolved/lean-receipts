module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2ac82b0ca056; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   DirichletEigenvalueRatioBounds.Plane
--   DirichletEigenvalueRatioBounds.planarLaplacian
--   DirichletEigenvalueRatioBounds.planeEuclideanEquiv.symm
--   DirichletEigenvalueRatioBounds.planeEuclideanEquiv
--   DirichletEigenvalueRatioBounds.IsTestFunction
--   DirichletEigenvalueRatioBounds.euclidDot
--   DirichletEigenvalueRatioBounds.planeGrad
--   DirichletEigenvalueRatioBounds.besselFirstZeroZero
--   DirichletEigenvalueRatioBounds.besselFirstZeroOne
--   DirichletEigenvalueRatioBounds.ashbaughBenguriaConstant
--   DirichletEigenvalueRatioBounds.DirichletFirstThreeSpectrum
--   DirichletEigenvalueRatioBounds.AffineBoundSegment
--   DirichletEigenvalueRatioBounds.certifiedCurveSegments

theorem DirichletEigenvalueRatioBounds.planarLaplacian_eq_mathlib_laplacian :
    ∀ {u : DirichletEigenvalueRatioBounds.Plane → ℝ},
      ContDiff ℝ 2 u →
        ∀ (p : DirichletEigenvalueRatioBounds.Plane),
          DirichletEigenvalueRatioBounds.planarLaplacian u p =
            Laplacian.laplacian (u ∘ ⇑DirichletEigenvalueRatioBounds.planeEuclideanEquiv.symm)
              (DirichletEigenvalueRatioBounds.planeEuclideanEquiv p) := by
  sorry

theorem DirichletEigenvalueRatioBounds.greens_first_identity_testFunction :
    ∀ {Ω : Set DirichletEigenvalueRatioBounds.Plane}
      {u φ : DirichletEigenvalueRatioBounds.Plane → ℝ},
      ContDiff ℝ 2 u →
        DirichletEigenvalueRatioBounds.IsTestFunction Ω φ →
          ∫ (p : DirichletEigenvalueRatioBounds.Plane),
              DirichletEigenvalueRatioBounds.euclidDot (DirichletEigenvalueRatioBounds.planeGrad u p)
                (DirichletEigenvalueRatioBounds.planeGrad φ p) =
            ∫ (p : DirichletEigenvalueRatioBounds.Plane), -DirichletEigenvalueRatioBounds.planarLaplacian u p * φ p := by
  sorry

theorem DirichletEigenvalueRatioBounds.besselFirstZeroZero_mem_and_bounds :
    0 <
        DirichletEigenvalueRatioBounds.besselFirstZeroZero ∧
      Complex.besselJ 0 ↑DirichletEigenvalueRatioBounds.besselFirstZeroZero = 0 ∧
        24048 / 10000 < DirichletEigenvalueRatioBounds.besselFirstZeroZero ∧
          DirichletEigenvalueRatioBounds.besselFirstZeroZero < 3 ∧
            ∀ (x : ℝ), 0 < x → Complex.besselJ 0 ↑x = 0 → DirichletEigenvalueRatioBounds.besselFirstZeroZero ≤ x := by
  sorry

theorem DirichletEigenvalueRatioBounds.besselFirstZeroOne_mem_and_bounds :
    0 <
        DirichletEigenvalueRatioBounds.besselFirstZeroOne ∧
      Complex.besselJ 1 ↑DirichletEigenvalueRatioBounds.besselFirstZeroOne = 0 ∧
        2 < DirichletEigenvalueRatioBounds.besselFirstZeroOne ∧
          DirichletEigenvalueRatioBounds.besselFirstZeroOne < 38318 / 10000 ∧
            ∀ (x : ℝ), 0 < x → Complex.besselJ 1 ↑x = 0 → DirichletEigenvalueRatioBounds.besselFirstZeroOne ≤ x := by
  sorry

theorem DirichletEigenvalueRatioBounds.ashbaughBenguriaConstant_lt_rational :
    DirichletEigenvalueRatioBounds.ashbaughBenguriaConstant <
        367067281 / 144576576 ∧
      367067281 / 144576576 < 2539 / 1000 := by
  sorry

theorem DirichletEigenvalueRatioBounds.yang_first_inequality_planar :
    ∀ {Ω : Set DirichletEigenvalueRatioBounds.Plane}
      (S : DirichletEigenvalueRatioBounds.DirichletFirstThreeSpectrum Ω),
      (S.lam3 - S.lam1) * (S.lam3 - 3 * S.lam1) + (S.lam3 - S.lam2) * (S.lam3 - 3 * S.lam2) ≤ 0 := by
  sorry

theorem DirichletEigenvalueRatioBounds.planar_dirichlet_certified_curve_lt :
    ∀ {Ω : Set DirichletEigenvalueRatioBounds.Plane}
      (S : DirichletEigenvalueRatioBounds.DirichletFirstThreeSpectrum Ω)
      {I : DirichletEigenvalueRatioBounds.AffineBoundSegment},
      I ∈ DirichletEigenvalueRatioBounds.certifiedCurveSegments →
        ↑I.xLo ≤ S.lam2 / S.lam1 → S.lam2 / S.lam1 ≤ ↑I.xHi → S.lam3 / S.lam1 < I.eval (S.lam2 / S.lam1) := by
  sorry

theorem DirichletEigenvalueRatioBounds.planar_dirichlet_third_eigenvalue_ratio_lt :
    ∀
      {Ω : Set DirichletEigenvalueRatioBounds.Plane} (S : DirichletEigenvalueRatioBounds.DirichletFirstThreeSpectrum Ω),
      S.lam2 / S.lam1 ≤ DirichletEigenvalueRatioBounds.ashbaughBenguriaConstant → S.lam3 / S.lam1 < 3775663 / 1024000 := by
  sorry

theorem DirichletEigenvalueRatioBounds.planar_dirichlet_sum_eigenvalue_ratio_lt :
    ∀
      {Ω : Set DirichletEigenvalueRatioBounds.Plane} (S : DirichletEigenvalueRatioBounds.DirichletFirstThreeSpectrum Ω),
      S.lam2 / S.lam1 ≤ DirichletEigenvalueRatioBounds.ashbaughBenguriaConstant →
        (S.lam2 + S.lam3) / S.lam1 < 5400747 / 1024000 := by
  sorry

theorem DirichletEigenvalueRatioBounds.planar_dirichlet_reciprocal_gap_sum_ratio_lt :
    ∀
      {Ω : Set DirichletEigenvalueRatioBounds.Plane} (S : DirichletEigenvalueRatioBounds.DirichletFirstThreeSpectrum Ω),
      S.lam2 / S.lam1 ≤ DirichletEigenvalueRatioBounds.ashbaughBenguriaConstant →
        2 / (DirichletEigenvalueRatioBounds.ashbaughBenguriaConstant - 1) ≤
            S.lam1 / (S.lam2 - S.lam1) + S.lam1 / (S.lam3 - S.lam1) →
          (S.lam2 + S.lam3) / S.lam1 < 1345251 / 256000 := by
  sorry

end