module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 70018e6f893f; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SparseDeterminant.rate
--   SparseDeterminant.slope
--   SparseDeterminant.PlaneComponents
--   SparseDeterminant.binaryLift

theorem SparseDeterminant.bruhn_rautenbach :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ (i j : Fin n), A i j = 0 ∨ A i j = 1) → ∑ i, ∑ j, A i j ≤ 3 * ↑n → |A.det| ≤ 24 ^ (↑n / 7) := by
  sorry

theorem SparseDeterminant.det_le_budget :
    ∀ (r : ℕ),
      3 ≤ r →
        r ≤ 14 →
          ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
            (∀ (i j : Fin n), A i j = 0 ∨ A i j = 1) →
              ∑ i, ∑ j, A i j ≤ ↑r * ↑n → |A.det| ≤ (↑r * (↑r - 1) ^ ((↑r ^ 2 - ↑r) / 2)) ^ (↑n / (↑r ^ 2 - ↑r + 1)) := by
  sorry

theorem SparseDeterminant.det_le_all_count :
    ∀ (r : ℕ),
      3 ≤ r →
        r ≤ 14 →
          ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
            (∀ (i j : Fin n), A i j = 0 ∨ A i j = 1) →
              |A.det| ≤ Real.exp (↑n * SparseDeterminant.rate ↑r + SparseDeterminant.slope ↑r * (∑ i, ∑ j, A i j - ↑r * ↑n)) := by
  sorry

theorem SparseDeterminant.det_lt_budget_of_not_dvd :
    ∀ (r : ℕ),
      3 ≤ r →
        r ≤ 14 →
          ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
            (∀ (i j : Fin n), A i j = 0 ∨ A i j = 1) →
              ∑ i, ∑ j, A i j ≤ ↑r * ↑n →
                ¬↑r ^ 2 - ↑r + 1 ∣ ↑n → |A.det| < (↑r * (↑r - 1) ^ ((↑r ^ 2 - ↑r) / 2)) ^ (↑n / (↑r ^ 2 - ↑r + 1)) := by
  sorry

theorem SparseDeterminant.slope_pos :
    ∀ (r : ℝ), 2 < r → 0 < SparseDeterminant.slope r := by
  sorry

theorem SparseDeterminant.det_eq_all_count_iff :
    ∀ (r : ℕ),
      3 ≤ r →
        r ≤ 14 →
          ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
            (∀ (i j : Fin n), A i j = 0 ∨ A i j = 1) →
              (|A.det| =
                  Real.exp (↑n * SparseDeterminant.rate ↑r + SparseDeterminant.slope ↑r * (∑ i, ∑ j, A i j - ↑r * ↑n)) ↔
                SparseDeterminant.PlaneComponents (SparseDeterminant.binaryLift A) ↑r) := by
  sorry

theorem SparseDeterminant.det_eq_budget_iff :
    ∀ (r : ℕ),
      3 ≤ r →
        r ≤ 14 →
          ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
            (∀ (i j : Fin n), A i j = 0 ∨ A i j = 1) →
              ∑ i, ∑ j, A i j ≤ ↑r * ↑n →
                (|A.det| = (↑r * (↑r - 1) ^ ((↑r ^ 2 - ↑r) / 2)) ^ (↑n / (↑r ^ 2 - ↑r + 1)) ↔
                  SparseDeterminant.PlaneComponents (SparseDeterminant.binaryLift A) ↑r) := by
  sorry

end