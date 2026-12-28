module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 045a5b9a2e9b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   VertexSample.Dist
--   VertexSample.Family
--   VertexSample.TV
--   VertexSample.InLaw

theorem VertexSample.one_time :
    ∀ (a : ℕ → ℝ → VertexSample.Dist) (μ : ℝ → VertexSample.Dist),
      (∀ (n : ℕ), VertexSample.Family (a n)) →
        VertexSample.Family μ →
          ∀ (s : ℝ),
            0 < s → (VertexSample.TV (fun n => a n s) (μ s) ↔ ∀ (t : ℝ), 0 < t → VertexSample.TV (fun n => a n t) (μ t)) := by
  sorry

theorem VertexSample.one_time_discrete :
    ∀ (a : ℕ → ℝ → VertexSample.Dist) (μ : ℝ → VertexSample.Dist),
      (∀ (n : ℕ), VertexSample.Family (a n)) →
        VertexSample.Family μ →
          ∀ (s : ℝ),
            0 < s →
              (VertexSample.InLaw (fun n => a n s) (μ s) ↔ ∀ (t : ℝ), 0 < t → VertexSample.InLaw (fun n => a n t) (μ t)) := by
  sorry

end