import Mathlib

/-!
# Sum of odd minimal excludants of bipartitions: definitions

Definitions follow Lin and Liu, "The minimal excludant of bipartitions"
(RACSAM 120 (2026), Paper 18), as restated in Anakha V and C. Ray,
arXiv:2612.27984, Section 1:

* `mex π` is the smallest positive integer that is not a part of the partition `π`;
* a bipartition of `n` is a pair `(π₁, π₂)` of partitions with `|π₁| + |π₂| = n`;
* `mex₂ (π₁, π₂) = min (mex π₁) (mex π₂)`;
* `sigmaMexTwoOdd n` is the sum of `mex₂ π` over the bipartitions `π` of `n`
  whose `mex₂` is odd.

These are the definitions used by every theorem of this project.
-/

namespace Solution

/-- Some positive integer is missing from the parts of a partition of `n`: `n + 1` is. -/
theorem exists_missing {n : ℕ} (p : Nat.Partition n) : ∃ k, 0 < k ∧ k ∉ p.parts := by
  refine ⟨n + 1, Nat.succ_pos n, fun h => ?_⟩
  have := Nat.Partition.le_of_mem_parts h
  omega

/-- The minimal excludant: the least positive integer that is not a part. -/
def mex {n : ℕ} (p : Nat.Partition n) : ℕ := Nat.find (exists_missing p)

/-- `mex₂` of the bipartition `(p, r)`. -/
def mexTwo {a b : ℕ} (p : Nat.Partition a) (r : Nat.Partition b) : ℕ := min (mex p) (mex r)

/-- `σmex₂ᵒ(n)`: the sum of the odd values of `mex₂` over all bipartitions of `n`. -/
def sigmaMexTwoOdd (n : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (n + 1), ∑ p : Nat.Partition a, ∑ r : Nat.Partition (n - a),
    if mexTwo p r % 2 = 1 then mexTwo p r else 0

end Solution
