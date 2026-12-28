import Pack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Pack
theorem mask_set (w n q : ℕ) (hq : q < 2^n) :
    (mask w n).testBit (w*q+(w-1)) = true := by
  induction n generalizing q with
  | zero =>
    have : q=0 := by simpa using hq
    simp [mask,this,Nat.shiftLeft_eq]
  | succ n ih =>
    rw [mask,Nat.testBit_or]
    by_cases h : q < 2^n
    · simp [ih q h]
    rw [pow_succ] at hq
    have h1 : q-2^n < 2^n := by omega
    have h2 : w*2^n ≤ w*q := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.testBit_shiftLeft]
    have eq : w*q+(w-1)-w*2^n = w*(q-2^n)+(w-1) := by rw [Nat.mul_sub]; omega
    simp [eq, ih _ h1,show w*q+(w-1) ≥ w*2^n by omega]

theorem low_block {x i : ℕ} (hx : x.testBit i = false) : x % 2^(i+1) < 2^i := by
  let r := x % 2^(i+1)
  have hr : r < 2^(i+1) := Nat.mod_lt _ (by positivity)
  have hb : r.testBit i = false := by simp [r, hx]
  by_contra! h
  change 2^i ≤ r at h
  rw [pow_succ] at hr
  have h1 := Nat.testBit_lt_two_pow (show r-2^i < 2^i by omega)
  have h2 := Nat.testBit_two_pow_add_eq (r-2^i) i
  rw [Nat.add_sub_of_le h, hb, h1] at h2
  contradiction

theorem blocks {n w d : ℕ} (hw : 0 < w)
    (hsize : n >>> (w*2^d) = 0) (htest : n &&& mask w d = 0) (q : ℕ) :
    (n:ℤ) % ((2:ℤ)^w)^(q+1) < ((2:ℤ)^(w-1))*((2:ℤ)^w)^q := by
  have hx : n.testBit (w*q+(w-1)) = false := by
    by_cases h : q < 2^d
    · have e := congrArg (fun t : ℕ => t.testBit (w*q+(w-1))) htest
      simpa [Nat.testBit_and,mask_set w d q h] using e
    · rw [Nat.shiftRight_eq_div_pow] at hsize
      have lt := (Nat.div_eq_zero_iff_lt (by positivity : 0 < 2^(w*2^d))).mp hsize
      apply Nat.testBit_lt_two_pow
      exact lt.trans_le (Nat.pow_le_pow_right (by decide)
        ((Nat.mul_le_mul_left w (Nat.le_of_not_gt h)).trans (by omega)))
  have res := low_block hx
  rw [show w*q+(w-1)+1=w*(q+1) by rw [Nat.mul_succ];omega, pow_mul,
    pow_add 2 (w*q) (w-1), pow_mul 2 w q, mul_comm ((2^w)^q)] at res
  exact_mod_cast res
end Pack


