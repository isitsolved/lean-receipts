module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt b99663fd81da; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   FreudArrays.err

theorem FreudShooting.three :
    ∀ (a b : ℝ),
      a = 1 / 2 ∧ b = 3 / 2 ∨ a = 3 / 2 ∧ b = 297 / 2 ∨ a = 297 / 2 ∧ b = 150 →
        ∃ x,
          x 0 = 1 ∧
            a < x 1 ∧
              x 1 < b ∧ (∀ (i : ℕ), 0 < x (i + 1)) ∧ ∀ (i : ℕ), ↑i + 1 = x (i + 1) * (x i + x (i + 1) + x (i + 2) - 150) := by
  sorry

theorem FreudArrays.step :
    ∀ (a b c d e n k h : ℝ),
      have u := b * (a - c);
      have v := c * (b - d);
      have w := d * (c - e);
      FreudArrays.err (b + h * u) (c + h * v) (d + h * w) n (k + 2 * h) =
        FreudArrays.err b c d n k + h * c * (FreudArrays.err a b c (n - 1) k - FreudArrays.err c d e (n + 1) k) +
          h ^ 2 * v * (u + v + w + 2) := by
  sorry

theorem FreudArrays.propagate :
    ∀ (G : ℕ → ℕ → ℝ) (i p R : ℕ) (eps c B : ℝ),
      0 ≤ c →
        (∀ (n : ℕ), i ≤ n → n < i + p → ∀ j ≤ R, G n j ≤ eps + c * ∑ q ∈ Finset.range j, G (n + 1) q) →
          (∀ j ≤ R, G (i + p) j ≤ B) →
            ∀ j ≤ R, G i j ≤ eps * ∑ s ∈ Finset.range p, ↑(j.choose s) * c ^ s + B * ↑(j.choose p) * c ^ p := by
  sorry

end