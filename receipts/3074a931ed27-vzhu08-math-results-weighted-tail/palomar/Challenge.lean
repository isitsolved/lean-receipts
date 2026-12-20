module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3074a931ed27; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem RarePatterns.weighted_tail :
    ∀ (u : ℕ → ℝ) (N : ℕ) (lam : ℝ),
      0 ≤ lam →
        ∑ k ∈ Finset.range (N + 1), ↑k ^ 2 * |∑ j ∈ Finset.range (N + 1), if k ≤ j then u j else 0| ≤
          2 * ∑ j ∈ Finset.range N, (↑j + 1) ^ 2 * |(↑j + 1) * u (j + 1) - lam * u j| +
            2 * lam * (8 * lam + 1) ^ 2 * ∑ j ∈ Finset.range (N + 1), |u j| := by
  sorry

end