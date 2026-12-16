module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5ab825a904c0; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Atoms.Atom
--   Atoms.Maps

theorem Atoms.continuum_noncomputable_atoms :
    ∃ R,
      Cardinal.mk ↑R = Cardinal.continuum ∧
        (∀ x ∈ R, Atoms.Atom x ∧ ¬Computable x) ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬Atoms.Maps x y := by
  sorry

end