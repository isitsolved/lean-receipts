module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5b50ade54562; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SDS.c0
--   FCcopy.IsPractical
--   FCcopy.practicalH

theorem SDS.infinitely_many_divisor_representable :
    ∀ (N : ℕ),
      ∃ n,
        N < n ∧ ∀ (m : ℕ), 1 ≤ m → m ≤ n → ∃ F ⊆ n.divisors, ↑F.card ≤ SDS.c0 * Real.log (Real.log ↑n) ^ 2 ∧ ∑ d ∈ F, d = m := by
  sorry

theorem FCcopy.erdos_18a :
    ∃ C,
      0 < C ∧ ∃ᶠ (m : ℕ) in Filter.atTop, FCcopy.IsPractical m ∧ ↑(FCcopy.practicalH m) < Real.log (Real.log ↑m) ^ C := by
  sorry

end