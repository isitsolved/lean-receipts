module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 06d02f2bfbc4; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem SignObstruction.nonlinear_alice_mass :
    ∀ {Ω : Type} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
      [MeasureTheory.IsProbabilityMeasure μ] {f : N18.Strategy Ω} {p : ℝ},
      1 / 2 < p →
        p < 1 →
          N18.Simulates p μ f →
            ∃ S, MeasurableSet S ∧ N18.Restriction.fraction p ≤ μ.real S ∧ ∀ ω ∈ S, ¬∃ X, N18.IsSign X (f.alice ω) := by
  sorry

theorem SignObstruction.no_alice_sign :
    ∀ {Ω : Type} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
      [MeasureTheory.IsProbabilityMeasure μ] {f : N18.Strategy Ω} {p : ℝ},
      1 / 2 < p → p < 1 → N18.Simulates p μ f → ¬∀ᵐ (ω : Ω) ∂μ, ∃ X, N18.IsSign X (f.alice ω) := by
  sorry

end