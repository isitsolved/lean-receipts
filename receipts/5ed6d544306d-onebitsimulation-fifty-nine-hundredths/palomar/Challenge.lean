module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5ed6d544306d; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem OneBitSimulation.fifty_nine_hundredths :
    ∀ {p : ℝ}, 59 / 100 ≤ p → p < 1 → N18.OneBit p := by
  sorry

theorem OneBitSimulation.fifty_nine_hundredths_projective :
    ∀ {p : ℝ}, 59 / 100 ≤ p → p < 1 → N18.Quantum.ProjectiveOneBit p := by
  sorry

theorem OneBitSimulation.question_iff_below_fifty_nine_hundredths :
    N18.Question ↔
      ∀ (p : ℝ), 1 / 2 < p → p < 59 / 100 → N18.OneBit p := by
  sorry

theorem OneBitSimulation.not_question_iff_fifty_nine_hundredths_witness :
    ¬N18.Question ↔
      ∃ p,
        1 / 2 < p ∧
          p < 59 / 100 ∧ ∃ ι x t w L, (∀ (ω : N18.Plan), ∑ i, w i * N18.vertex t ω i ≤ L) ∧ L < ∑ i, w i * (t i).target p := by
  sorry

end