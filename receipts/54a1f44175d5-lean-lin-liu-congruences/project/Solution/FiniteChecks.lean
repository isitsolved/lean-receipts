import Solution.Defs

/-!
# Finite checks (`native_decide`)

Evaluates `sigmaMexTwoOdd n` from the definition, by brute force over Mathlib's
`Nat.Partition`, for `n ≤ 16`, and checks every instance of Conjecture 1.1 with
`a n + b ≤ 16`. A finite anchor for `code/verify.py`; the general proof is in
`Solution.Main`.
-/

namespace Solution

/-- The values `σmex₂ᵒ(0), …, σmex₂ᵒ(16)`, from the definition. -/
theorem sigmaMexTwoOdd_values :
    (List.range 17).map sigmaMexTwoOdd =
      [1, 2, 4, 8, 15, 26, 48, 80, 135, 220, 356, 560, 876, 1342, 2040, 3056, 4540] := by
  native_decide

/-- Every instance of Conjecture 1.1 with `a n + b ≤ 16` holds. -/
theorem conjecture_small_cases :
    (sigmaMexTwoOdd 2 % 4 = 0 ∧ sigmaMexTwoOdd 12 % 4 = 0) ∧           -- (10,2,2)
    (sigmaMexTwoOdd 6 % 4 = 0 ∧ sigmaMexTwoOdd 16 % 4 = 0) ∧           -- (10,6,2)
    (sigmaMexTwoOdd 2 % 4 = 0 ∧ sigmaMexTwoOdd 16 % 4 = 0) ∧           -- (14,2,2)
    sigmaMexTwoOdd 10 % 4 = 0 ∧                                         -- (14,10,2)
    sigmaMexTwoOdd 12 % 4 = 0 ∧                                         -- (14,12,2)
    (sigmaMexTwoOdd 6 % 8 = 0 ∧ sigmaMexTwoOdd 14 % 8 = 0) ∧           -- (8,6,3)
    (sigmaMexTwoOdd 7 % 16 = 0 ∧ sigmaMexTwoOdd 15 % 16 = 0) := by     -- (8,7,4)
  have h := sigmaMexTwoOdd_values
  simp only [List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.cons_append, List.cons.injEq] at h
  omega

end Solution
