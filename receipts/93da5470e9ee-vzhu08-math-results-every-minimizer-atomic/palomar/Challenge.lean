module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 93da5470e9ee; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem HeatBoundary.every_minimizer_atomic :
    ∀ (c : ℝ),
      0 < c →
        ∀ (y : ℝ → ℝ),
          MeasureTheory.MemLp y 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)) →
            (¬∀ᵐ (x : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo 0 1), y x = c) →
              have ω := fun n => ↑n * Real.pi;
              have σ := fun n => (-1) ^ (n + 1);
              have b := fun n => (∫ (x : ℝ) in Set.Ioo 0 1, y x * Real.sin (ω n * x)) / ω n;
              have feasible := fun S μ =>
                (∀ (i : Bool), MeasureTheory.IsFiniteMeasure (μ i) ∧ (μ i) (Set.Icc 0 S)ᶜ = 0) ∧
                  ∀ (n : ℕ),
                    0 < n →
                      ∫ (s : ℝ), Real.exp (-ω n ^ 2 * s) ∂μ false + σ n * ∫ (s : ℝ), Real.exp (-ω n ^ 2 * s) ∂μ true =
                        (1 + σ n) * c / ω n ^ 2 - b n * Real.exp (-ω n ^ 2 * S);
              have times := {S | 0 < S ∧ ∃ μ, feasible S μ ∧ ∀ (i : Bool), (μ i).AbsolutelyContinuous MeasureTheory.volume};
              ∃ T,
                0 < T ∧
                  IsGLB times T ∧
                    (∃ μ, feasible T μ) ∧
                      (∀ (S : ℝ), 0 < S → S < T → ¬∃ μ, feasible S μ) ∧
                        ∃ Q,
                          (∀ (i : Bool),
                              AnalyticOnNhd ℝ (Q i) (Set.Ioi 0) ∧ (∃ s, 0 < s ∧ Q i s ≠ 0) ∧ ∀ s ∈ Set.Ioc 0 T, 0 ≤ Q i s) ∧
                            ∀ (μ : Bool → MeasureTheory.Measure ℝ),
                              feasible T μ →
                                ∀ (i : Bool),
                                  (μ i) {s | s ∈ Set.Ioc 0 T ∧ Q i s = 0}ᶜ = 0 ∧
                                    (∀ (ε : ℝ), 0 < ε → {s | ε ≤ s ∧ (μ i) {s} ≠ 0}.Finite) ∧
                                      {s | (μ i) {s} ≠ 0}.Infinite ∧
                                        Filter.Tendsto (fun h => ((μ i) (Set.Icc 0 h)).toReal / h)
                                          (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
  sorry

end