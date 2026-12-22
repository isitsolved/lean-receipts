module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ba1562364398; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Theory.AdSAnalytic.F
--   Theory.AdSSeries.a
--   Theory.AdSSeries.g
--   Theory.AdSSeries.psi
--   Theory.AdSSeries.chi
--   Theory.AdSConverge.Hyp
--   Theory.AdSAnalytic.ConvergentSolution
--   Theory.AdSAnalytic.EvalCalculus
--   Theory.AdSRegular.Fields
--   Theory.AdSRegular.evolution

theorem Theory.AdSAnalytic.lowest_mode_solution :
    ∀ {c : ℝ},
      |c| ≤ 1 / 400000 →
        (Theory.AdSAnalytic.F c).Solves (1 / 60000) 2 ∧
          (∀ y ∈ Set.Icc 0 1, (Theory.AdSAnalytic.F c).Ψ (0, y) = c) ∧
            (∀ y ∈ Set.Icc 0 1, (Theory.AdSAnalytic.F c).X (0, y) = 0) ∧
              ∀ t ∈ Set.Ioo (-(1 / 60000)) (1 / 60000), ∀ y ∈ Set.Icc 0 1, 99 / 100 ≤ (Theory.AdSAnalytic.F c).A (t, y) := by
  sorry

theorem Theory.AdSSeries.solution_unique :
    ∀ (c : ℝ) {Ψ χ : Theory.DoubleSeries.Formal},
      (∀ (n : ℕ), Theory.DoubleSeries.coeff₂ Ψ 0 n = if n = 0 then c else 0) →
        (∀ (n : ℕ), Theory.DoubleSeries.coeff₂ χ 0 n = 0) →
          Theory.DoubleSeries.dt Ψ = Theory.AdSSeries.a Ψ χ * χ →
            Theory.DoubleSeries.dt χ =
                8 * (Theory.AdSSeries.a Ψ χ * Theory.AdSSeries.g Ψ) +
                  4 * Theory.DoubleSeries.Y * Theory.DoubleSeries.dy (Theory.AdSSeries.a Ψ χ * Theory.AdSSeries.g Ψ) →
              Ψ = Theory.AdSSeries.psi c ∧ χ = Theory.AdSSeries.chi c := by
  sorry

theorem Theory.AdSAnalytic.centre_coefficient :
    ∀ (c : ℝ), Theory.DoubleSeries.coeff₂ (Theory.AdSSeries.psi c) 2 0 = -8 * c := by
  sorry

theorem Theory.AdSConverge.hyp_all :
    ∀ {c : ℝ},
      |c| ≤ 1 / 400000 → ∀ (M : ℕ), Theory.AdSConverge.Hyp 60000 |c| M (Theory.AdSSeries.psi c) (Theory.AdSSeries.chi c) := by
  sorry

theorem Theory.AdSConverge.convergentSolution :
    Theory.AdSAnalytic.ConvergentSolution := by
  sorry

theorem Theory.DoubleSeriesEval.evalCalculus :
    ∀ (τ r : ℝ), Theory.AdSAnalytic.EvalCalculus τ r := by
  sorry

theorem Theory.AdSRegular.lt_one_of_data :
    ∀ (F : Theory.AdSRegular.Fields) {τ r c : ℝ},
      0 < τ →
        1 < r →
          F.Solves τ r →
            (∀ y ∈ Set.Icc 0 1, F.Ψ (0, y) = c) →
              (∀ y ∈ Set.Icc 0 1, F.X (0, y) = 0) → c ≠ 0 → ∀ y ∈ Set.Ioo 0 1, F.A (0, y) < 1 := by
  sorry

theorem Theory.AdSRegular.evolution_solves :
    ∀ {F : Theory.AdSRegular.Fields} {τ r : ℝ} {θ : ℝ → ℝ} (h : F.Solves τ r)
      (hr : 1 < r) (hθ : ContDiff ℝ (↑⊤) θ) (hm : ∀ (t : ℝ), θ t ∈ Set.Ioo (-τ) τ) {T : ℝ},
      (∀ t ∈ Set.Icc 0 T, ∀ᶠ (u : ℝ) in nhds t, θ u = u) → (Theory.AdSRegular.evolution F θ h hr hθ hm).solves T := by
  sorry

theorem Theory.AdSAnalytic.exists_nontrivial_evolution :
    ∀ (k : ℕ) {ε : ℝ},
      0 < ε → ∃ T, 0 < T ∧ ∃ s, s.solves T ∧ s.small k ε ∧ ∃ x ∈ Set.Ioo 0 (Real.pi / 2), s.A (T, x) < 1 := by
  sorry

end