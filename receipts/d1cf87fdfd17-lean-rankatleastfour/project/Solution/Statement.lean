import Solution.Defs

/-!
# The main claim

Rank of the abelian group `E_{4,k(m)}(ℚ(m))` = its rank as a `ℤ`-module (`Module.rank ℤ`,
the supremum of the cardinalities of `ℤ`-linearly independent families).
-/

namespace Solution

open Defs

/-- **Question 6.1, answered (lower bound, what the question asks):**
`rank E_{4,k(m)}(ℚ(m)) ≥ 4` for `k(m) = -(m² + 21)/(m² + 119)`. -/
def RankAtLeastFour : Prop := (4 : Cardinal) ≤ Module.rank ℤ Points

/-- The full claim of the paper: `rank E_{4,k(m)}(ℚ(m)) = 4`. -/
def RankExactlyFour : Prop := Module.rank ℤ Points = 4

/-- The bridge to the source's own equation: `(x, y) ↦ (abc x, abc y)` maps solutions of
`E_{4,k} : y² = (ax+1)(bx+1)(cx+1)` onto affine points of the model (when `abc ≠ 0`). -/
def ModelIsSourceCurve : Prop :=
  ∀ x y : Qm, OnE4k kSub x y ↔
    (E4k kSub).toAffine.Equation (a kSub * b kSub * c kSub * x) (a kSub * b kSub * c kSub * y)

end Solution
