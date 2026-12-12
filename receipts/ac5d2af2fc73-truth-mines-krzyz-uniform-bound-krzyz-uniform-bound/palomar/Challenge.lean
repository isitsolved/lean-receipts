module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ac5d2af2fc73; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem KrzyzUniformBound.krzyz_uniform_bound_multiband_lt :
    ∀ (f : ℂ → ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) →
        (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
          (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) → ∀ (n : ℕ), 1 ≤ n → ‖iteratedDeriv n f 0 / ↑n.factorial‖ < 85084 / 100000 := by
  sorry

end