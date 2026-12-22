module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 50d433bc8801; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Weiss.separation :
    ∀ (a : ℕ → ℝ),
      (∀ (j : ℕ), 0 < a j) →
        (∀ (j : ℕ), a (j + 1) = a j / 2) →
          ∀ (M N : ℕ) (r w : ℕ → ℝ),
            (∀ (k : ℕ), 0 < r k) →
              (∀ (k : ℕ), 0 ≤ w k) →
                ∑ k ∈ Finset.range M, w k ≤ 1 →
                  ∑ k ∈ Finset.range M, w k * ∑ j ∈ Finset.range N, r k * a j / (r k ^ 2 + a j ^ 2) ≤ 4 ∧
                    ∑ j ∈ Finset.range N, a j / a j = ↑N ∧ ∑ j ∈ Finset.range N, a j * a j / (a j + a j) ^ 2 = ↑N / 4 := by
  sorry

theorem Weiss.band_weights :
    ∀ (r a t : ℝ),
      0 < r →
        0 < a →
          0 ≤ t →
            (r ≤ a → a ≤ 2 * r → 2 / 9 ≤ r * a / (r + a) ^ 2) ∧
              r * a / (r ^ 2 + a ^ 2 + t) ≤ 1 / 2 ∧
                r * a / (r ^ 2 + a ^ 2 + t) ≤ a / r ∧ r * a / (r ^ 2 + a ^ 2 + t) ≤ r / a := by
  sorry

end