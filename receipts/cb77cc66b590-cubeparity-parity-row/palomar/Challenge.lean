module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt cb77cc66b590; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   CubeParity.Cube
--   CubeParity.total
--   CubeParity.distance
--   CubeParity.parity
--   CubeParity.diff
--   CubeParity.entry
--   CubeParity.PosSemidefinite

theorem CubeParity.parity_row :
    ∀ (n : Nat) (f : Nat → Rat) (x : CubeParity.Cube n),
      (CubeParity.total n fun y => f (CubeParity.distance n x y) * CubeParity.parity n y) =
        CubeParity.parity n x * CubeParity.diff n f := by
  sorry

theorem CubeParity.parity_eigenvalue :
    ∀ (x : CubeParity.Cube 8),
      (CubeParity.total 8 fun y => CubeParity.entry (CubeParity.distance 8 x y) * CubeParity.parity 8 y) =
        CubeParity.parity 8 x * (-190592 / 1063516360725) := by
  sorry

theorem CubeParity.not_posSemidefinite :
    ¬CubeParity.PosSemidefinite 8 CubeParity.entry := by
  sorry

end