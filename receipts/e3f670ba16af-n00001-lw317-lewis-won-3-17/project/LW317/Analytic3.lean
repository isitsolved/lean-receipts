import LW317.Analytic2

/-!
# Rows `m ≥ 128`: size of the new row and the sign at `t = h(m-1)`

`S₂ = ∑_{j ≤ m} j² W(m+1, j, η-2) ≤ 3/5`, and then `F_t(m+1) < F_t(m)` at `t = h(m-1)`.
-/

open Real Finset

namespace LW317

open N00001

/-- `exp (1/k) ≤ b` as soon as `b^k ≥ 2.7182818286 > e`. -/
theorem exp_inv_le (k : ℕ) (hk : 1 ≤ k) (b : ℝ) (hb : 0 < b) (h : 2.7182818286 ≤ b ^ k) :
    Real.exp (1 / k) ≤ b := by
  by_contra hc
  push_neg at hc
  have h1 : b ^ k < Real.exp (1 / k) ^ k := pow_lt_pow_left₀ hc hb.le (by omega)
  have h2 : Real.exp (1 / k) ^ k = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]; congr 1; field_simp
  have := Real.exp_one_lt_d9
  linarith

theorem e4 : Real.exp (1 / 4) ≤ 1.2841 := by
  have := exp_inv_le 4 (by norm_num) 1.2841 (by norm_num) (by norm_num); simpa using this
theorem e48 : Real.exp (1 / 48) ≤ 1.0211 := by
  have := exp_inv_le 48 (by norm_num) 1.0211 (by norm_num) (by norm_num); simpa using this
theorem e12 : Real.exp (1 / 12) ≤ 1.087 := by
  have := exp_inv_le 12 (by norm_num) 1.087 (by norm_num) (by norm_num); simpa using this
theorem e8 : Real.exp (1 / 8) ≤ 1.1332 := by
  have := exp_inv_le 8 (by norm_num) 1.1332 (by norm_num) (by norm_num); simpa using this

theorem nat_four_pow (j : ℕ) (hj : 12 ≤ j) : 4 ^ j * j ≤ j.factorial := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ]
    calc 4 ^ n * 4 * (n + 1) ≤ 4 ^ n * n * (n + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ ≤ n.factorial * (n + 1) := Nat.mul_le_mul_right _ ih
      _ = (n + 1) * n.factorial := by ring

theorem nat_twelve_pow (j : ℕ) (hj : 3 ≤ j) : 400 * j ≤ 12 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith

theorem nat_two_pow (n : ℕ) (hn : 40 ≤ n) : 100 * n ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    have h40 : 40 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hn
    have h1 : 3 * n ^ 2 + 3 * n + 1 ≤ n ^ 3 := by nlinarith
    have : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by nlinarith
    calc 100 * (n + 1) ^ 3 ≤ 100 * (2 * n ^ 3) := Nat.mul_le_mul_left _ this
      _ = 2 * (100 * n ^ 3) := by ring
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left _ ih
      _ = 2 ^ n * 2 := by ring

/-- `e - 2 ≥ (m+1)(log m - 1/8)` and `e - 2 ≥ (m+1)(log(m+1) - 2)`, `e = η(m)`, `m ≥ 128`. -/
theorem eta_lower2 (m : ℕ) (hm : 128 ≤ m) :
    ((m : ℝ) + 1) * (Real.log m - 1 / 8) ≤ eta m - 2 ∧
      ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) - 2) ≤ eta m - 2 := by
  have hm' : (128 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 := (eta_bounds m (by omega)).1
  have hl := log_le_lin (m : ℝ) hm'
  have hlog0 := three_le_log (m : ℝ) hm'
  constructor
  · nlinarith
  · have hm0 : (0 : ℝ) < m := by linarith
    have hlm1 : Real.log ((m : ℝ) + 1) ≤ Real.log m + 1 / m := by
      have : Real.log ((m : ℝ) + 1) = Real.log m + Real.log (1 + 1 / m) := by
        rw [← Real.log_mul hm0.ne' (by positivity)]; congr 1; field_simp
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1 / m by positivity)
      linarith
    have : ((m : ℝ) + 1) * (1 / m) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ hm0]; linarith
    nlinarith

/-- `U_j ≤ (1/j!) (e^{1/8} (m+1) / (2 (m+1-j)))^j` for `1 ≤ j`, `2j ≤ m`. -/
theorem U_le (m j : ℕ) (hm : 128 ≤ m) (hj1 : 1 ≤ j) (hj : 2 * j ≤ m) :
    W (m + 1) j (eta m - 2) ≤
      ((1 / (j.factorial : ℝ)) *
        (Real.exp (1 / 8) * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1 - j))) ^ j) ^ 2 := by
  have hm' : (128 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hjr : (2 : ℝ) * j ≤ m := by exact_mod_cast hj
  have hp : (0 : ℝ) < (m : ℝ) + 1 - j := by linarith
  have hc2 : ((m + 1 - j : ℕ) : ℝ) = (m : ℝ) + 1 - j := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hc3 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  unfold W
  apply pow_le_pow_left₀ (mul_nonneg (a_nonneg _ _) (by positivity))
  -- the coefficient
  have ha : a (m + 1) j ≤ (((m : ℝ) + 1) * m / 2) ^ j / ((j.factorial : ℝ) * ((m : ℝ) + 1 - j) ^ j) := by
    rw [a_eq (m + 1) j (by omega)]
    have hQu := Q_upper (m + 1 - j) j
    have hsum : ((m + 1 - j + j : ℕ) : ℝ) = (m : ℝ) + 1 := by
      rw [Nat.sub_add_cancel (by omega)]; push_cast; ring
    rw [hsum, show (m : ℝ) + 1 - 1 = m by ring] at hQu
    have hD := (descF_bounds (m + 1) j).1
    rw [hc2] at hD
    have hD0 : (0 : ℝ) < ((m : ℝ) + 1 - j) ^ j := by positivity
    have hf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
    rw [div_le_div_iff₀ (lt_of_lt_of_le hD0 hD) (by positivity)]
    calc (Q (m + 1 - j) j : ℝ) * ((j.factorial : ℝ) * ((m : ℝ) + 1 - j) ^ j)
        = ((Q (m + 1 - j) j : ℝ) * j.factorial) * ((m : ℝ) + 1 - j) ^ j := by ring
      _ ≤ (((m : ℝ) + 1) * m / 2) ^ j * ((m + 1).descFactorial j : ℝ) :=
          mul_le_mul hQu hD hD0.le (by positivity)
  -- the scalar power
  have hpow : ((((m + 1 - j : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ))) ^ (eta m - 2) ≤ (Real.exp (1 / 8) / m) ^ j := by
    rw [hc2, hc3]
    have he2 := (eta_lower2 m hm).1
    have hlog0 := three_le_log (m : ℝ) hm'
    have hE : 0 ≤ eta m - 2 := by nlinarith
    have hb : ((m : ℝ) + 1 - j) / ((m : ℝ) + 1) ≤ Real.exp (-(j / ((m : ℝ) + 1))) := by
      have := Real.add_one_le_exp (-(j / ((m : ℝ) + 1)))
      have e : ((m : ℝ) + 1 - j) / ((m : ℝ) + 1) = -(j / ((m : ℝ) + 1)) + 1 := by field_simp; ring
      linarith
    calc (((m : ℝ) + 1 - j) / ((m : ℝ) + 1)) ^ (eta m - 2)
        ≤ (Real.exp (-(j / ((m : ℝ) + 1)))) ^ (eta m - 2) := Real.rpow_le_rpow (by positivity) hb hE
      _ = Real.exp (-(j / ((m : ℝ) + 1)) * (eta m - 2)) := by rw [← Real.exp_mul]
      _ ≤ Real.exp (j * (1 / 8 - Real.log m)) := by
          apply Real.exp_le_exp.mpr
          have : (j : ℝ) / ((m : ℝ) + 1) * (((m : ℝ) + 1) * (Real.log m - 1 / 8)) ≤
              (j : ℝ) / ((m : ℝ) + 1) * (eta m - 2) := mul_le_mul_of_nonneg_left he2 (by positivity)
          have e : (j : ℝ) / ((m : ℝ) + 1) * (((m : ℝ) + 1) * (Real.log m - 1 / 8)) =
              j * (Real.log m - 1 / 8) := by field_simp
          nlinarith
      _ = (Real.exp (1 / 8) / m) ^ j := by
          rw [Real.exp_natCast_mul, Real.exp_sub, Real.exp_log hm0]
  calc a (m + 1) j * ((((m + 1 - j : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ))) ^ (eta m - 2)
      ≤ ((((m : ℝ) + 1) * m / 2) ^ j / ((j.factorial : ℝ) * ((m : ℝ) + 1 - j) ^ j)) *
          (Real.exp (1 / 8) / m) ^ j := mul_le_mul ha hpow (by positivity) (by positivity)
    _ = (1 / (j.factorial : ℝ)) *
        (Real.exp (1 / 8) * ((m : ℝ) + 1) / (2 * ((m : ℝ) + 1 - j))) ^ j := by
        rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow]
        field_simp

end LW317
