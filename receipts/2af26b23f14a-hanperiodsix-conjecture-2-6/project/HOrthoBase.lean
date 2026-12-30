import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-! A family of orthogonal polynomials over the field with two elements.
Its moment sequence is characterized by d(2i) = 1 and d(2i+1) = 1+d(i).
-/
namespace Han.Ortho
open Polynomial
open scoped CharTwo
noncomputable section

abbrev F := ZMod 2
abbrev R := Polynomial F

def lm (d : ℕ → F) : R →ₗ[F] F :=
  Polynomial.lsum fun k => (d k) • (LinearMap.id : F →ₗ[F] F)

@[simp] theorem lm_mono (d : ℕ → F) (k : ℕ) (a : F) :
    lm d (monomial k a) = d k * a := by
  simp [lm, Polynomial.sum_monomial_index, mul_comm]

@[simp] theorem lm_pow (d : ℕ → F) (k : ℕ) : lm d (X^k) = d k := by
  rw [← monomial_one_right_eq_X_pow, lm_mono, mul_one]

@[simp] theorem lm_one (d : ℕ → F) : lm d 1 = d 0 := by
  simpa using lm_pow d 0

@[simp] theorem lm_X (d : ℕ → F) : lm d X = d 1 := by
  simpa using lm_pow d 1

theorem scalar_cases (a : F) : a = 0 ∨ a = 1 := by
  have h := ZMod.val_lt a
  have : a.val = 0 ∨ a.val = 1 := by omega
  rcases this with h | h
  · left
    simpa [h] using (ZMod.natCast_zmod_val a).symm
  · right
    simpa [h] using (ZMod.natCast_zmod_val a).symm

/-- Additive induction over the monomials of F₂[X]. -/
theorem by_powers {M : R → Prop} (z : M 0) (x : ∀ i, M (X^i))
    (a : ∀ p q, M p → M q → M (p+q)) (p : R) : M p := by
  refine Polynomial.induction_on' p a ?_
  intro n r
  rcases scalar_cases r with rfl | rfl
  · simpa using z
  · rw [monomial_one_right_eq_X_pow]
    exact x n

structure Digits (d : ℕ → F) : Prop where
  even : ∀ k, d (2*k) = 1
  odd : ∀ k, d (2*k+1) = 1 + d k

def op : ℕ → R
  | 0 => 1
  | 1 => X
  | n+2 => (X+1)*op (n+1) + op n

@[simp] theorem op_zero : op 0 = 1 := rfl
@[simp] theorem op_one : op 1 = X := rfl

theorem op_next (n : ℕ) :
    op (n+2) = (X+1)*op (n+1) + op n := rfl

theorem op_back (n : ℕ) :
    (X+1)*op (n+1) = op (n+2) + op n := by
  rw [op_next, CharTwo.add_cancel_right]

theorem op_shift (n : ℕ) :
    X*op (n+1) = op (n+2) + op (n+1) + op n := by
  rw [add_right_comm, ← op_back, add_mul, one_mul, CharTwo.add_cancel_right]

@[simp] theorem op_at_one (n : ℕ) : (op n).eval 1 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih _ => simp [op_next, ih]

variable {d : ℕ → F}

theorem Digits.square (hd : Digits d) (p : R) : lm d (p^2) = p.eval 1 := by
  induction p using by_powers with
  | z => simp
  | x i =>
    rw [← pow_mul, Nat.mul_comm, lm_pow, hd.even]
    simp
  | a p q hp hq => rw [CharTwo.add_sq, map_add, hp, hq, eval_add]

theorem Digits.shift_square (hd : Digits d) (p : R) :
    lm d ((X+1)*p^2) = lm d p := by
  induction p using by_powers with
  | z => simp
  | x i =>
    rw [← pow_mul, Nat.mul_comm, add_mul, one_mul, ← pow_succ', map_add,
      lm_pow, lm_pow, lm_pow, hd.even, hd.odd, add_comm 1, CharTwo.add_cancel_right]
  | a p q hp hq => rw [CharTwo.add_sq, mul_add, map_add, hp, hq, map_add]

theorem Digits.self (hd : Digits d) (i : ℕ) : lm d (op i * op i) = 1 := by
  rw [← sq, hd.square, op_at_one]

theorem Digits.grams (hd : Digits d) (n i : ℕ) (hi : i ≤ n) :
    lm d (op n * op i) = if n = i then 1 else 0 := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    rw [hd.self, if_pos rfl]
  | one =>
    have h0 : d 0 = 1 := by simpa using hd.even 0
    have h1 : d 1 = 0 := by simpa [h0] using hd.odd 0
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp [h1]
    · rw [hd.self, if_pos rfl]
  | more n h₀ h₁ =>
    by_cases h : n+2 = i
    · subst i
      rw [hd.self, if_pos rfl]
    rw [if_neg h]
    by_cases h' : n+1 = i
    · subst i
      rw [op_next, add_mul, _root_.mul_assoc, ← sq, map_add, hd.shift_square,
        mul_comm (op n), h₁ n (by omega), if_neg (by omega), add_zero]
      simpa using h₁ 0 (by omega)
    rw [op_next, add_mul, mul_right_comm, mul_comm ((X+1) * op i), map_add, h₀ i (by omega)]
    cases i with
    | zero =>
      rw [op_zero, mul_one, ← op_one, ← op_zero, mul_add, map_add,
        h₁ 1 (by omega), h₁ 0 (by omega), if_neg (show n+1 ≠ 0 by omega), add_zero]
      by_cases hc : n = 0
      · subst n
        simp
      · rw [if_neg (by omega), if_neg hc, add_zero]
    | succ j =>
      rw [op_back, mul_add, map_add,
        h₁ (j+2) (by omega), h₁ j (by omega), if_neg (show n+1 ≠ j by omega),
        add_zero]
      by_cases hc : n = j+1
      · rw [if_pos hc, if_pos (by omega), CharTwo.add_self_eq_zero]
      · rw [if_neg hc, if_neg (by omega), add_zero]

theorem Digits.moment (hd : Digits d) (n i : ℕ) (hi : i ≤ n) :
    lm d (op n * X^i) = if n = i then 1 else 0 := by
  induction i generalizing n with
  | zero => simpa using hd.grams n 0 hi
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_succ', ← mul_assoc, mul_comm (op (n+1)), op_shift,
        add_mul, add_mul, map_add, map_add, ih (n+2) (by omega),
        ih (n+1) (by omega), ih n (by omega),
        if_neg (show n+2 ≠ i by omega), if_neg (show n+1 ≠ i by omega)]
      simp

end
end Han.Ortho
