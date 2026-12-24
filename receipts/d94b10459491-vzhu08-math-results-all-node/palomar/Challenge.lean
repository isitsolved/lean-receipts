module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d94b10459491; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem LegendreDeficit.all_node :
    ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ] (R : Ω → ℝ),
      (∀ᵐ (ω : Ω) ∂μ, 0 < R ω) →
        ∀ (B : ℝ → ℝ) (K : ℝ),
          (∀ (v : ℝ), 0 < v → v ≤ 1 → B v = ∫ (ω : Ω), v * R ω / (v + R ω) ∂μ) →
            (∀ (v : ℝ), 0 < v → v ≤ 1 → MeasureTheory.Integrable (fun ω => v * R ω / (v + R ω)) μ) →
              B 1 < K → ∀ (v : ℝ), 0 < v → v ≤ 1 → 0 < B v ∧ B v ≤ B 1 ∧ B v < K := by
  sorry

end