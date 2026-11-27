module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt fd526b321dd4; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   DensityHypothesis.Statement
--   DensityHypothesis.zetaZeroCount

theorem DensityHypothesis.densityHypothesis_of_RH :
    RiemannHypothesis → DensityHypothesis.Statement := by
  sorry

theorem DensityHypothesis.zetaZeroCount_eq_zero_of_RH :
    RiemannHypothesis →
      ∀ {σ : ℝ}, 1 / 2 < σ → ∀ (T : ℝ), DensityHypothesis.zetaZeroCount σ T = 0 := by
  sorry

theorem Density.zeroCountOn_le_of_jensen :
    ∀ {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ},
      0 < r →
        r < R →
          1 ≤ M →
            AnalyticOnNhd ℂ f (Metric.closedBall c R) →
              f c ≠ 0 →
                (∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M) →
                  ∀ {S : Set ℂ},
                    S ⊆ Metric.closedBall c r → ↑(Complex.zeroCountOn f S) ≤ Real.log (M / ‖f c‖) / Real.log (R / r) := by
  sorry

theorem Density.zeroCountOn_riemannZeta_eq_xiZeta :
    ∀ {S : Set ℂ},
      (∀ s ∈ S, -2 < s.re) → Complex.zeroCountOn riemannZeta S = Complex.zeroCountOn Erdos985.Analytic.xiZeta S := by
  sorry

theorem Density.zeroCountOn_xiZeta_le :
    ∃ A,
      0 < A ∧
        ∀ (r : ℝ),
          1 ≤ r → ∀ S ⊆ Metric.closedBall 0 r, ↑(Complex.zeroCountOn Erdos985.Analytic.xiZeta S) ≤ A * r * Real.log (r + 2) := by
  sorry

theorem Density.zeroCountOn_riemannZeta_le_of_subset_strip :
    ∃ C,
      0 < C ∧
        ∀ (T : ℝ),
          2 ≤ T → ∀ S ⊆ {s | 0 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T}, ↑(Complex.zeroCountOn riemannZeta S) ≤ C * T * Real.log T := by
  sorry

theorem Density.zeroCountOn_riemannZeta_le_of_subset_box :
    ∃ C,
      0 < C ∧
        ∀ (T : ℝ),
          ∀ S ⊆ {s | 0 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im - T| ≤ 1}, ↑(Complex.zeroCountOn riemannZeta S) ≤ C * Real.log (|T| + 2) := by
  sorry

end