module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ac5c00f49651; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ConsecutivePatterns.IsPermutation
--   ConsecutivePatterns.alpha
--   ConsecutivePatterns.MaxPairConjecture

theorem ConsecutivePatterns.isPermutation_14253 :
    ConsecutivePatterns.IsPermutation 5 [1, 4, 2, 5, 3] := by
  sorry

theorem ConsecutivePatterns.isPermutation_31425 :
    ConsecutivePatterns.IsPermutation 5 [3, 1, 4, 2, 5] := by
  sorry

theorem ConsecutivePatterns.alpha_12345_23451_eight :
    ConsecutivePatterns.alpha {[1, 2, 3, 4, 5], [2, 3, 4, 5, 1]} 8 = 38136 := by
  sorry

theorem ConsecutivePatterns.alpha_14253_31425_eight :
    ConsecutivePatterns.alpha {[1, 4, 2, 5, 3], [3, 1, 4, 2, 5]} 8 = 38137 := by
  sorry

theorem ConsecutivePatterns.alpha_lt_eight :
    ConsecutivePatterns.alpha {[1, 2, 3, 4, 5], [2, 3, 4, 5, 1]} 8 <
      ConsecutivePatterns.alpha {[1, 4, 2, 5, 3], [3, 1, 4, 2, 5]} 8 := by
  sorry

theorem ConsecutivePatterns.maxPairConjecture_false :
    ¬ConsecutivePatterns.MaxPairConjecture := by
  sorry

end