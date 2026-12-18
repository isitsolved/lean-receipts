import Mathlib.NumberTheory.Bernoulli
import Supercongruences.Defs

/-!
# Euler numbers

`euler` satisfies the defining recurrence of the Euler numbers (`sech t = ∑ E_n t^n/n!`) for every `n`.
-/

namespace Supercongruences

open Finset

private theorem list_sum_map_range (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

theorem eulerList_length (n : ℕ) : (eulerList n).length = n + 1 := by
  induction n with
  | zero => simp [eulerList]
  | succ n ih => simp [eulerList, ih]

theorem eulerList_getD (n k : ℕ) (hk : k ≤ n) : (eulerList n).getD k 0 = euler k := by
  induction n with
  | zero => obtain rfl : k = 0 := by omega
            rfl
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · rw [← ih (by omega), eulerList, List.getD_append _ _ _ _ (by rw [eulerList_length]; omega)]
    · obtain rfl : k = n + 1 := by omega
      rfl

/-- `E_0 = 1`. -/
theorem euler_zero : euler 0 = 1 := rfl

/-- The recurrence that defines the Euler numbers: for `n ≥ 1`,
`∑_{k ≤ n, n - k even} C(n,k) E_k = 0`, the coefficient of `t^n/n!` in `cosh t · sech t = 1`. -/
theorem euler_recurrence (n : ℕ) :
    ∑ k ∈ range (n + 2), (if (n + 1 - k) % 2 = 0 then ((n + 1).choose k : ℚ) * euler k else 0)
      = 0 := by
  rw [sum_range_succ]
  have h : euler (n + 1) = (eulerList (n + 1)).getD (n + 1) 0 := rfl
  rw [Nat.sub_self, if_pos rfl, Nat.choose_self, Nat.cast_one, one_mul, h, eulerList]
  rw [List.getD_append_right _ _ _ _ (by rw [eulerList_length]), eulerList_length, Nat.sub_self,
    List.getD_cons_zero, list_sum_map_range]
  have : ∑ k ∈ range (n + 1),
      (if (n + 1 - k) % 2 = 0 then ((n + 1).choose k : ℚ) * (eulerList n).getD k 0 else 0)
      = ∑ k ∈ range (n + 1),
      (if (n + 1 - k) % 2 = 0 then ((n + 1).choose k : ℚ) * euler k else 0) :=
    sum_congr rfl fun k hk => by rw [eulerList_getD n k (by simp at hk; omega)]
  rw [this]; ring

end Supercongruences
