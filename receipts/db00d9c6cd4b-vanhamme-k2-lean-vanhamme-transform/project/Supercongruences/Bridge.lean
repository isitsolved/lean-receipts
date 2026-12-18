import Supercongruences.Statements

/-!
# The computable definitions agree with the stated ones
-/

namespace Supercongruences

open Finset

theorem poch_eq_ascPochhammer (a : ℚ) (k : ℕ) : poch a k = (ascPochhammer ℚ k).eval a := by
  induction k with
  | zero => simp [poch]
  | succ k ih => simp [poch, ascPochhammer_succ_right, ih]

theorem term_eq_A (k : ℕ) : term k = A k := by
  simp [term, A, poch_eq_ascPochhammer]

theorem Ksum_eq_S (n : ℕ) : Ksum n = S n := by
  induction n with
  | zero => simp [Ksum, S]
  | succ n ih => rw [Ksum, sum_range_succ, ← Ksum, ih, term_eq_A, S]

end Supercongruences
