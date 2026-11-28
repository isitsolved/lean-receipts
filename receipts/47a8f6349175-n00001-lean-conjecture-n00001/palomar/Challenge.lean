module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 47a8f6349175; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   N00001.F
--   N00001.hfun
--   N00001.

theorem N00001.conjecture_N00001 :
    ∀ (τ : ℕ → ℝ),
      (∀ (m : ℕ), 2 ≤ m → N00001.F (τ m) (m + 1) = N00001.F (τ m) m) →
        Filter.Tendsto (fun m => N00001.hfun m - τ m - N00001.μ * Real.log ↑m) Filter.atTop (nhds (3 * N00001.μ)) := by
  sorry

theorem N00001.crossing_unique :
    ∀ (m : ℕ),
      2 ≤ m →
        ∃ τ,
          N00001.F τ (m + 1) = N00001.F τ m ∧
            (∀ t < τ, N00001.F t (m + 1) < N00001.F t m) ∧
              (∀ (t : ℝ), τ < t → N00001.F t m < N00001.F t (m + 1)) ∧ ∀ (t : ℝ), N00001.F t (m + 1) = N00001.F t m → t = τ := by
  sorry

end