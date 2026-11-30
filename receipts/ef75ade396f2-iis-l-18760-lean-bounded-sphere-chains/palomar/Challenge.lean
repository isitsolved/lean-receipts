module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ef75ade396f2; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   HohnGraph.SharedPath

theorem HohnGraph.bounded_sphere_chains :
    ∃ B, ∀ (n : ℕ) (a : HohnGraph.SharedPath n), n + 1 ≤ B := by
  sorry

end