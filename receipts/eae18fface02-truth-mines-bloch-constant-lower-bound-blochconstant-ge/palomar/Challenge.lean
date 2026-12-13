module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt eae18fface02; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   BlochConstantLowerBound.blochConstant

theorem BlochConstantLowerBound.blochConstant_ge_rational :
    44841271 / 100000000 ≤ BlochConstantLowerBound.blochConstant := by
  sorry

theorem BlochConstantLowerBound.blochConstant_lower_bound_improved :
    √3 / 4 + 77 / 5000 ≤ BlochConstantLowerBound.blochConstant := by
  sorry

theorem BlochConstantLowerBound.blochConstant_gt_wikstrom_2026 :
    √3 / 4 + 153 / 10000 < BlochConstantLowerBound.blochConstant := by
  sorry

theorem BlochConstantLowerBound.blochConstant_lower_bound :
    √3 / 4 + 2 * 10 ^ (-4) ≤ BlochConstantLowerBound.blochConstant := by
  sorry

end