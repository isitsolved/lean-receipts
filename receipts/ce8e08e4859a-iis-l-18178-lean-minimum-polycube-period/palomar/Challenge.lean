module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ce8e08e4859a; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   CubeCells.IsTailPeriod
--   CubeCells.Polycube
--   CubeCells.affineCount
--   CubeCells.minimumClasses
--   CubeCells.Pt

theorem CubeCells.minimum_polycube_period :
    CubeCells.IsTailPeriod 48 ∧ ∀ (p : ℕ), 0 < p → CubeCells.IsTailPeriod p → 48 ≤ p := by
  sorry

theorem CubeCells.minimum_spec :
    ∀ (n : ℕ),
      (∃ S, CubeCells.Polycube S ∧ S.card = n + 1 ∧ CubeCells.affineCount S = CubeCells.minimumClasses (n + 1)) ∧
        ∀ (S : Finset CubeCells.Pt),
          CubeCells.Polycube S → S.card = n + 1 → CubeCells.minimumClasses (n + 1) ≤ CubeCells.affineCount S := by
  sorry

end