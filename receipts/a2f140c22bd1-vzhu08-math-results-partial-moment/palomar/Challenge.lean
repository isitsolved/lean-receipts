module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a2f140c22bd1; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem LegendreMoment.partial_moment :
    ∀ (m : ℕ) (b x : ℕ → ℝ) (C : ℝ),
      0 < m →
        0 ≤ b 0 →
          b 0 < 1 →
            b m = 1 →
              (∀ j ∈ Finset.range m, b j < b (j + 1)) →
                (∀ j ∈ Finset.range m, (b j + b (j + 1)) / 2 < x j) →
                  (∀ j ∈ Finset.range m, x j < C * ((b j + b (j + 1)) / 2)) →
                    1 < (2 * ∑ j ∈ Finset.range m, x j * (b (j + 1) - b j)) / (1 - b 0 ^ 2) ∧
                      (2 * ∑ j ∈ Finset.range m, x j * (b (j + 1) - b j)) / (1 - b 0 ^ 2) < C := by
  sorry

end