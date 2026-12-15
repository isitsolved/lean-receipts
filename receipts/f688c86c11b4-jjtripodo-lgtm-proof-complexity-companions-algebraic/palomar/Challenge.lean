module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt f688c86c11b4; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   PHP.Cube
--   PHP.PlainSource
--   PHP.RawWeakeningIdentity
--   PHP.FunctionalSource
--   PHP.optimalPlainMass
--   PHP.optimalFunctionalMass
--   PHP.Refutation
--   PHP.Plain

theorem PHP.algebraic_diagonal_separation :
    ∀ (n : ℕ),
      1 ≤ n →
        (∀ (t : ℕ) (s d : Fin t → PHP.Cube (2 * n) n) (a : Fin t → ℝ),
            (∀ (i : Fin t), PHP.PlainSource (s i)) →
              PHP.RawWeakeningIdentity s d a → Real.exp (149 / 1000 * ↑n - 8) ≤ ∑ i, |a i|) ∧
          ∃ t s d a, (∀ (i : Fin t), PHP.FunctionalSource (s i)) ∧ PHP.RawWeakeningIdentity s d a ∧ ∑ i, |a i| ≤ 16 * ↑n ^ 3 := by
  sorry

theorem PHP.plain_subexponential_iff :
    ∀ (m n : ℕ → ℕ),
      Filter.Tendsto n Filter.atTop Filter.atTop →
        (∀ᶠ (i : ℕ) in Filter.atTop, n i < m i) →
          (Filter.Tendsto (fun i => Real.log (PHP.optimalPlainMass (m i) (n i)) / ↑(n i)) Filter.atTop (nhds 0) ↔
            Filter.Tendsto (fun i => ↑(m i) / ↑(n i)) Filter.atTop Filter.atTop) := by
  sorry

theorem PHP.functional_polynomial_threshold :
    ∀ (m n : ℕ → ℕ),
      Filter.Tendsto n Filter.atTop Filter.atTop →
        (∀ᶠ (i : ℕ) in Filter.atTop, n i < m i) →
          ((∃ C A, 0 < C ∧ ∀ᶠ (i : ℕ) in Filter.atTop, PHP.optimalFunctionalMass (m i) (n i) ≤ C * ↑(n i) ^ A) ↔
            ∃ C, 0 ≤ C ∧ ∀ᶠ (i : ℕ) in Filter.atTop, ↑(2 * n i - m i) ^ 2 ≤ C * ↑(n i) * Real.log ↑(n i)) := by
  sorry

theorem PHP.plain_sharpened_rate :
    ∀ {m n t : ℕ},
      1 ≤ n → m ≤ 2 * n → ∀ (r : PHP.Refutation PHP.Plain t), Real.exp (162 / 1000 * ↑n - 15) ≤ r.mass := by
  sorry

end