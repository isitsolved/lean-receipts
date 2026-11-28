import Mathlib

/-!
# Roller Coaster permutations: definitions

`tDef l` is the Ahmed–Snevily statistic of a sequence `l`: the sum, over all subsequences `τ`
of `l` of length at least 3, of `i(τ) + d(τ)`, where `i(τ)` and `d(τ)` are the numbers of maximal
increasing and maximal decreasing runs of contiguous entries of `τ`.

`W f 0 0 N` is the weighted count of "turning" triples used in the proof.
-/

namespace RC

open Finset

/-- Scan adjacent pairs of the list. A pair `a, b` has direction `decide (a < b)`.
A maximal run in direction `inc` starts at every pair that has direction `inc` and is not
preceded by a pair of the same direction. -/
def runsAux (inc : Bool) : Option Bool → List ℤ → ℕ
  | prev, a :: b :: rest =>
      (if decide (a < b) = inc ∧ prev ≠ some (decide (a < b)) then 1 else 0)
        + runsAux inc (some (decide (a < b))) (b :: rest)
  | _, _ => 0

/-- Number of maximal increasing runs of contiguous entries. -/
def incRuns (l : List ℤ) : ℕ := runsAux true none l

/-- Number of maximal decreasing runs of contiguous entries. -/
def decRuns (l : List ℤ) : ℕ := runsAux false none l

/-- `i(τ) + d(τ)`. -/
def idRuns (l : List ℤ) : ℕ := incRuns l + decRuns l

/-- The statistic `t`: sum of `i(τ) + d(τ)` over all subsequences `τ` of length at least 3. -/
def tDef (l : List ℤ) : ℕ :=
  ((l.sublists.filter (fun τ => decide (3 ≤ τ.length))).map idRuns).sum

/-- `X a b c = 1` if `b` is a peak or a valley between `a` and `c`
(the direction changes at `b`), else `0`. -/
def X (a b c : ℤ) : ℕ := if decide (a < b) = decide (b < c) then 0 else 1

/-- Weighted count of turning triples `i < j < k` with `a ≤ i` and `m ≤ k < N`,
with weight `2 ^ (N - 1 - k) * 2 ^ (i - a)`. -/
def W (f : ℕ → ℤ) (a m N : ℕ) : ℕ :=
  ∑ k ∈ Ico m N, 2 ^ (N - 1 - k) * ∑ j ∈ range k, ∑ i ∈ range j,
    if a ≤ i then 2 ^ (i - a) * X (f i) (f j) (f k) else 0

end RC
