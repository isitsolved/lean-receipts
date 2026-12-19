module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 402376a65b74; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   A60.mixingMatrix
--   A60.eigenvalue
--   A60.pathLabel
--   A60.BorelLaw
--   A60.SmallLaw
--   A60.ParityConsistent

theorem A60.uniform_average_mixing_iff_parity :
    ∀ (q : ℕ),
      3 ≤ q →
        ((∃ μ,
            MeasureTheory.IsProbabilityMeasure μ ∧
              ∀ (u v : Fin (q - 1)), ∫ (t : ℝ), A60.mixingMatrix (q - 1) t u v ∂μ = 1 / ↑(q - 1)) ↔
          ∀ (r s a b : Fin (q - 1)),
            A60.eigenvalue r - A60.eigenvalue s = A60.eigenvalue a - A60.eigenvalue b →
              (A60.pathLabel s - A60.pathLabel r) % 2 = (A60.pathLabel b - A60.pathLabel a) % 2) := by
  sorry

theorem A60.classification :
    ∀ (q : ℕ), 3 ≤ q → (A60.BorelLaw (q - 1) ↔ ¬(6 ∣ q ∧ 12 ≤ q) ∧ ¬15 ∣ q ∧ ¬21 ∣ q) := by
  sorry

theorem A60.finite_realization :
    ∀ {N : ℕ}, 2 ≤ N → A60.BorelLaw N → A60.SmallLaw N := by
  sorry

theorem A60.viren :
    ∀ (q : ℕ), 3 ≤ q → (A60.BorelLaw (q - 1) ↔ A60.ParityConsistent (q - 1)) := by
  sorry

end