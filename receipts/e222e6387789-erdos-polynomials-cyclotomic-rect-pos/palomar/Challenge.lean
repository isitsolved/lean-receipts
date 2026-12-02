module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt e222e6387789; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ErdosPolynomial.rect
--   ErdosPolynomial.rectangle
--   ErdosPolynomial.rectPoly

theorem ErdosPolynomial.rect_pos :
    ∀ (a b : ℕ) {θ : ℝ},
      0 < θ → θ < Real.pi → 0 < a → 0 < b → ↑a * θ ≤ Real.pi → ↑b * θ ≤ Real.pi → 0 < ErdosPolynomial.rect a b θ := by
  sorry

theorem ErdosPolynomial.center_kernel :
    ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] (k : ι → ι → ℝ)
      (w : ι → ℝ) (o : ι),
      (∀ (i j : ι), k i j = k j i) →
        (∀ (i : ι), ∑ j, k i j = if i = o then 1 else 0) →
          w o = 1 → ∑ i, ∑ j, k i j * w i * w j = 3 / 4 + ∑ i, ∑ j, k i j * (w i - 1 / 2) * (w j - 1 / 2) := by
  sorry

theorem ErdosPolynomial.strict_trace :
    ∀ {T n m V L : ℝ},
      0 < m →
        0 < n →
          2 * n + 1 - n ^ 2 * V ≤ T →
            2 * n - n ^ 2 / m + 3 / 4 - L / 4 ≤ T → n * V < 1 ∨ m * (L + 1) < 4 * n * (m - n) → n + 1 < T := by
  sorry

theorem ErdosPolynomial.rectangle_nonzero :
    ∀ (a b m : ℕ),
      0 < m → ErdosPolynomial.rectangle a b (Complex.exp (2 * ↑Real.pi * Complex.I / ↑m)) ≠ 0 := by
  sorry

theorem ErdosPolynomial.no_cyclotomic_factor :
    ∀ (a b m : ℕ), 0 < m → ¬Polynomial.cyclotomic m ℚ ∣ ErdosPolynomial.rectPoly a b := by
  sorry

end