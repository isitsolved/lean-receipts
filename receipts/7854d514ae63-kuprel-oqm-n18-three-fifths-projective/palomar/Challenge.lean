module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 7854d514ae63; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   N18.Quantum.ProjectiveOneBit
--   N18.OneBit
--   N18.Question
--   N18.Plan
--   N18.vertex

theorem N18.three_fifths_projective :
    ∀ {p : ℝ}, 3 / 5 ≤ p → p < 1 → N18.Quantum.ProjectiveOneBit p := by
  sorry

theorem N18.three_fifths :
    ∀ {p : ℝ}, 3 / 5 ≤ p → p < 1 → N18.OneBit p := by
  sorry

theorem N18.question_iff_below_three_fifths :
    N18.Question ↔ ∀ (p : ℝ), 1 / 2 < p → p < 3 / 5 → N18.OneBit p := by
  sorry

theorem N18.not_question_iff_three_fifths_witness :
    ¬N18.Question ↔
      ∃ p,
        1 / 2 < p ∧
          p < 3 / 5 ∧ ∃ ι x t w L, (∀ (ω : N18.Plan), ∑ i, w i * N18.vertex t ω i ≤ L) ∧ L < ∑ i, w i * (t i).target p := by
  sorry

end