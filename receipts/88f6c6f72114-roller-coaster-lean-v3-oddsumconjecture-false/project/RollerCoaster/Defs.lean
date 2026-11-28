import Mathlib

/-!
# Roller Coaster permutations: definitions

A run of a sequence is a maximal increasing or maximal decreasing block of adjacent entries.
`i(τ)` is the number of increasing runs of `τ`. `d(τ)` is the number of decreasing runs.

`tDef l` is the statistic of Ahmed and Snevily for a sequence `l`. It is the sum of
`i(τ) + d(τ)` over all subsequences `τ` of `l` of length at least 3.

`W f 0 0 N` is the weighted count of turning triples. The proof uses this count.
-/

namespace RC

open Finset

/-- Examine each pair of adjacent entries of the list. A pair `a, b` has the direction
`decide (a < b)`. A run in the direction `inc` starts at a pair with the direction `inc`,
if the pair before it does not have the same direction. -/
def runsAux (inc : Bool) : Option Bool → List ℤ → ℕ
  | prev, a :: b :: rest =>
      (if decide (a < b) = inc ∧ prev ≠ some (decide (a < b)) then 1 else 0)
        + runsAux inc (some (decide (a < b))) (b :: rest)
  | _, _ => 0

/-- The number of increasing runs. -/
def incRuns (l : List ℤ) : ℕ := runsAux true none l

/-- The number of decreasing runs. -/
def decRuns (l : List ℤ) : ℕ := runsAux false none l

/-- `i(τ) + d(τ)`. -/
def idRuns (l : List ℤ) : ℕ := incRuns l + decRuns l

/-- The statistic `t`. It is the sum of `i(τ) + d(τ)` over all subsequences `τ` of length
at least 3. -/
def tDef (l : List ℤ) : ℕ :=
  ((l.sublists.filter (fun τ => decide (3 ≤ τ.length))).map idRuns).sum

/-- `X a b c = 1` if the direction changes at `b`. Then `b` is a peak or a valley between
`a` and `c`. If the direction does not change, `X a b c = 0`. -/
def X (a b c : ℤ) : ℕ := if decide (a < b) = decide (b < c) then 0 else 1

/-- The weighted count of turning triples `i < j < k` with `a ≤ i` and `m ≤ k < N`.
The weight of a triple is `2 ^ (N - 1 - k) * 2 ^ (i - a)`. -/
def W (f : ℕ → ℤ) (a m N : ℕ) : ℕ :=
  ∑ k ∈ Ico m N, 2 ^ (N - 1 - k) * ∑ j ∈ range k, ∑ i ∈ range j,
    if a ≤ i then 2 ^ (i - a) * X (f i) (f j) (f k) else 0

end RC
