module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5715787798c2; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SixEquality.Edge
--   SixEquality.moment
--   SixEquality.standardWeight
--   SixEquality.namedWeights

theorem SixEquality.sharp_bound_and_all_extremizers :
    ∀ (w : SixEquality.Edge → ℝ),
      124 * SixEquality.moment w 4 ≤ 71 * SixEquality.moment w 2 ^ 2 ∧
        ((∃ k, w k ≠ 0) ∧ 124 * SixEquality.moment w 4 = 71 * SixEquality.moment w 2 ^ 2 ↔
          ∃ A, A.card = 3 ∧ ∃ c, c ≠ 0 ∧ w = fun k => c * SixEquality.standardWeight A k) := by
  sorry

theorem SixEquality.all_nonzero_extremizers :
    ∀ (w : SixEquality.Edge → ℝ),
      (∃ k, w k ≠ 0) ∧ 124 * SixEquality.moment w 4 = 71 * SixEquality.moment w 2 ^ 2 ↔
        ∃ A, A.card = 3 ∧ ∃ c, c ≠ 0 ∧ w = fun k => c * SixEquality.standardWeight A k := by
  sorry

theorem SixEquality.same_moment :
    ∀ (w : SixEquality.Edge → ℝ) (n : ℕ),
      SixEquality.moment w n = SixPoint.moment n (SixPoint.unpack (SixPoint.readings (SixEquality.namedWeights w))) := by
  sorry

end