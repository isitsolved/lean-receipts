import Mathlib

/-!
# Lewis–Won Conjecture 3.17: the finite rows `2 ≤ s ≤ 127`

`LW n m = ∑_{k=1}^m (S(m,k) k^(n-2m) k!)^2` is Lewis–Won's expression (3.1).
For each `s` we find `e` with `s (s-1)^(e+1) < s^(e+1)` (so every integer `n ≤ h(s-1)` has
`n ≤ 2s-2+e`) and check `LW (2s-2+e) (s+1) < LW (2s-2+e) s` whenever `s+1` is feasible.
The check runs in the kernel (`decide +kernel`) on Stirling rows built by the recurrence.
-/

open Finset

namespace LW317

/-- Lewis–Won (3.1) for equal end blocks `m`: `∑_{k=1}^m (S(m,k) k^(n-2m) k!)^2`. -/
def LW (n m : ℕ) : ℕ :=
  ∑ k ∈ Icc 1 m, (Nat.stirlingSecond m k * k ^ (n - 2 * m) * k.factorial) ^ 2

/-- One step of the Stirling recurrence on a row `[S(s,0), …, S(s,s)]`. -/
def nextRow (r : List ℕ) : List ℕ :=
  (List.range (r.length + 1)).map
    (fun k => k * r.getD k 0 + (if k = 0 then 0 else r.getD (k - 1) 0))

def row : ℕ → List ℕ
  | 0 => [1]
  | s + 1 => nextRow (row s)

theorem row_length : ∀ s, (row s).length = s + 1
  | 0 => rfl
  | s + 1 => by simp [row, nextRow, row_length s]

theorem getD_map_range (n k : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).getD k 0 = if k < n then f k else 0 := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, show n ≤ k by omega]

theorem row_getD : ∀ s k, (row s).getD k 0 = Nat.stirlingSecond s k
  | 0, k => by
    rcases k with _ | k
    · rfl
    · simp [row, Nat.stirlingSecond_zero_succ]
  | s + 1, k => by
    simp only [row, nextRow, row_length, getD_map_range]
    split_ifs with h1 h2
    · subst h2; simp [Nat.stirlingSecond_succ_zero]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [row_getD s, row_getD s, Nat.stirlingSecond_succ_succ]
      simp
    · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]

/-- The score of a row: `∑_{k < len} (k! r_k k^N)^2`. -/
def score (r : List ℕ) (N : ℕ) : ℕ :=
  ((List.range r.length).map (fun k => (k.factorial * r.getD k 0 * k ^ N) ^ 2)).sum

theorem score_row (s N : ℕ) (hs : 1 ≤ s) :
    score (row s) N = ∑ k ∈ Icc 1 s, (Nat.stirlingSecond s k * k ^ N * k.factorial) ^ 2 := by
  unfold score
  rw [row_length]
  have : ((List.range (s + 1)).map (fun k => (k.factorial * (row s).getD k 0 * k ^ N) ^ 2)).sum
      = ∑ k ∈ range (s + 1), (k.factorial * Nat.stirlingSecond s k * k ^ N) ^ 2 := by
    simp only [row_getD]
    rfl
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [this, Finset.sum_range_succ', Nat.stirlingSecond_succ_zero]
  simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by simp) (fun i _ => ?_)
  rw [add_comm 1 i]; ring

/-- Largest-ish exponent search: `eOf s` is the first `e` (from below) with `s (s-1)^(e+1) ≥ s^(e+1)` failing. -/
def eSearch (s : ℕ) : ℕ → ℕ → ℕ
  | 0, e => e
  | fuel + 1, e => if s ^ (e + 1) ≤ s * (s - 1) ^ (e + 1) then eSearch s fuel (e + 1) else e

def eOf (s : ℕ) : ℕ := eSearch s 2000 0

/-- The test for one row `s`. -/
def rowOK (s : ℕ) : Bool :=
  let e := eOf s
  let n := 2 * s - 2 + e
  (s ^ (e + 1) - s * (s - 1) ^ (e + 1) != 0) &&
    (if 2 * s + 2 ≤ n then (score (row s) (n - 2 * s) - score (row (s + 1)) (n - 2 * s - 2) != 0)
     else true)

def check : Bool := (List.range' 2 126).all rowOK

set_option maxRecDepth 100000 in
theorem check_eq : check = true := by decide +kernel

theorem LW_eq_score (n m : ℕ) (hm : 1 ≤ m) : LW n m = score (row m) (n - 2 * m) := by
  rw [score_row _ _ hm]; rfl

/-- The finite rows, in mathematical form. -/
theorem finite_rows (s : ℕ) (h2 : 2 ≤ s) (h127 : s ≤ 127) :
    ∃ e : ℕ, s * (s - 1) ^ (e + 1) < s ^ (e + 1) ∧
      (2 * s + 2 ≤ 2 * s - 2 + e → LW (2 * s - 2 + e) (s + 1) < LW (2 * s - 2 + e) s) := by
  have h := check_eq
  unfold check at h
  rw [List.all_eq_true] at h
  have hs := h s (List.mem_range'_1.mpr ⟨h2, by omega⟩)
  unfold rowOK at hs
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
  obtain ⟨h1, h3⟩ := hs
  refine ⟨eOf s, by omega, fun hn => ?_⟩
  rw [if_pos hn] at h3
  simp only [bne_iff_ne, ne_eq] at h3
  rw [LW_eq_score _ _ (by omega), LW_eq_score _ _ (by omega)]
  have e1 : 2 * s - 2 + eOf s - 2 * (s + 1) = 2 * s - 2 + eOf s - 2 * s - 2 := by omega
  rw [e1]
  omega

end LW317
