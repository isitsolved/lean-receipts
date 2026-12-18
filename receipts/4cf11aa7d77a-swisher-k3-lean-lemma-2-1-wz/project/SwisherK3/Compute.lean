import SwisherK3.Defs

/-!
# Computable forms, for exact kernel evaluation

`Sc`, `Ac` and `bern` are defined by structural recursion, so `decide +kernel` evaluates them.
`F_eq_Sc` and `bern_eq_bernoulli` (for every `n`) connect them to the statements.
-/

namespace SwisherK3

open Finset

/-- Rising factorial by recursion. -/
def poch (a : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => poch a k * (a + k)

/-- Computable `A(k)`. -/
def Ac (k : ℕ) : ℚ :=
  (42 * k + 5) * poch (1 / 2) k ^ 3 / (64 ^ k * (k.factorial : ℚ) ^ 3)

/-- `Sc n = ∑_{k<n} A(k)` by recursion. -/
def Sc : ℕ → ℚ
  | 0 => 0
  | n + 1 => Sc n + Ac n

/-- Bernoulli numbers by the recurrence `∑_{k<n} C(n,k) B_k = 0` (`n ≥ 2`), `B_0 = 1`. -/
def bernList : ℕ → List ℚ
  | 0 => [1]
  | n + 1 =>
    let l := bernList n
    let s := ((List.range (n + 1)).map fun k => ((n + 2).choose k : ℚ) * l.getD k 0).sum
    l ++ [-s / (n + 2)]

/-- Computable Bernoulli number. -/
def bern (n : ℕ) : ℚ := (bernList n).getD n 0

theorem poch_eq (a : ℚ) (k : ℕ) : poch a k = (ascPochhammer ℚ k).eval a := by
  induction k with
  | zero => simp [poch]
  | succ k ih => simp [poch, ascPochhammer_succ_right, ih]

theorem A_eq_Ac (k : ℕ) : A k = Ac k := by simp [A, Ac, poch_eq]

theorem sum_A_eq_Sc (n : ℕ) : ∑ k ∈ range n, A k = Sc n := by
  induction n with
  | zero => simp [Sc]
  | succ n ih => rw [sum_range_succ, ih, A_eq_Ac, Sc]

theorem F_eq_Sc (n : ℕ) : F n = Sc ((n - 1) / 2 + 1) := sum_A_eq_Sc _

private theorem list_sum_map_range (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

theorem bernList_length (n : ℕ) : (bernList n).length = n + 1 := by
  induction n with
  | zero => simp [bernList]
  | succ n ih => simp [bernList, ih]

theorem bernList_getD (n k : ℕ) (hk : k ≤ n) : (bernList n).getD k 0 = bern k := by
  induction n with
  | zero => obtain rfl : k = 0 := by omega
            rfl
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · rw [← ih (by omega), bernList, List.getD_append _ _ _ _ (by rw [bernList_length]; omega)]
    · obtain rfl : k = n + 1 := by omega
      rfl

theorem bern_succ (n : ℕ) :
    bern (n + 1) = -(∑ k ∈ range (n + 1), ((n + 2).choose k : ℚ) * bern k) / (n + 2) := by
  have h : bern (n + 1) = (bernList (n + 1)).getD (n + 1) 0 := rfl
  rw [h, bernList]
  rw [List.getD_append_right _ _ _ _ (by rw [bernList_length]), bernList_length, Nat.sub_self,
    List.getD_cons_zero, list_sum_map_range]
  congr 2
  refine sum_congr rfl fun k hk => ?_
  rw [bernList_getD n k (by simp at hk; omega)]

/-- The computable `bern` is Mathlib's `bernoulli`, for every `n`. -/
theorem bern_eq_bernoulli (n : ℕ) : bern n = bernoulli n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [bern, bernList]
    · rw [bern_succ]
      have hs := sum_bernoulli (n + 2)
      rw [if_neg (by omega), sum_range_succ] at hs
      have hsum : ∑ k ∈ range (n + 1), ((n + 2).choose k : ℚ) * bern k
          = ∑ k ∈ range (n + 1), ((n + 2).choose k : ℚ) * bernoulli k :=
        sum_congr rfl fun k hk => by rw [ih k (by simp at hk; omega)]
      rw [hsum]
      have hc : ((n + 2).choose (n + 1) : ℚ) = n + 2 := by
        rw [Nat.choose_succ_self_right]; push_cast; ring
      rw [hc] at hs
      field_simp
      linarith

end SwisherK3
