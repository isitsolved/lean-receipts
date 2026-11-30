module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt b5be7fb0110c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   HuberDisk.Plane
--   HuberDisk.hullArea

theorem HuberDisk.refutes_center_conjecture :
    ¬∀ (n : ℕ),
        0 < n → ∀ (c : HuberDisk.Plane), ∃ a b, HuberDisk.hullArea c ↑n ≤ HuberDisk.hullArea (↑a, ↑b) ↑n := by
  sorry

end