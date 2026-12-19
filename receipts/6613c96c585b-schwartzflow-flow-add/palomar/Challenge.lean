module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 6613c96c585b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SchwartzFlow.Point
--   SchwartzFlow.flow
--   SchwartzFlow.rate
--   SchwartzFlow.sample
--   SchwartzFlow.transported

theorem SchwartzFlow.flow_add :
    ∀ (s t : ℝ) (p : SchwartzFlow.Point),
      SchwartzFlow.flow (s + t) p = SchwartzFlow.flow s (SchwartzFlow.flow t p) := by
  sorry

theorem SchwartzFlow.factors :
    ∀ (t : ℝ) (p : SchwartzFlow.Point),
      Real.exp (t * SchwartzFlow.rate p) * Real.exp (-(t * SchwartzFlow.rate p)) = 1 := by
  sorry

theorem SchwartzFlow.weighted_value :
    ∀ (r : ℝ),
      ‖(SchwartzFlow.sample r).2.2.2‖ * ‖SchwartzFlow.transported (SchwartzFlow.sample r)‖ = Real.exp (r ^ 2 - 2) := by
  sorry

theorem SchwartzFlow.unbounded :
    ∀ (B : ℝ), ∃ p, B < ‖p.2.2.2‖ * ‖SchwartzFlow.transported p‖ := by
  sorry

theorem SchwartzFlow.no_schwartz :
    ¬∃ f, (fun p => f p) = SchwartzFlow.transported := by
  sorry

theorem SchwartzFlow.no_schwartz_ae :
    ∀ (μ : MeasureTheory.Measure SchwartzFlow.Point) [μ.IsOpenPosMeasure],
      ¬∃ f, (fun p => f p) =ᵐ[μ] SchwartzFlow.transported := by
  sorry

end