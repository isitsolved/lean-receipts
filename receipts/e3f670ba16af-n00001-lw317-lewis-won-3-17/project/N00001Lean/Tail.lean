import N00001Lean.Ratio3

/-!
# Tails, the exponent `E = h(m) - 2m`, and the factor `ρ = ((1+1/m)^d)^2`
-/

open Real Finset

namespace N00001

theorem W_zero (s : ℕ) (e : ℝ) (hs : 1 ≤ s) : W s 0 e = 1 := by
  unfold W a
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  simp only [Nat.sub_zero, Nat.stirlingSecond_self, Nat.cast_one, mul_one]
  rw [div_self (by positivity), div_self hs0.ne', Real.one_rpow]
  norm_num

set_option maxHeartbeats 1000000 in
/-- For `2(s-j) ≤ s`, `3 ≤ log s` and `e ≥ s(log s - 2)`: `W s j e ≤ (1/2)^s`. -/
theorem tail_bound (s j : ℕ) (e : ℝ) (hjs : j < s) (hk : 2 * (s - j) ≤ s)
    (hlog : 3 ≤ Real.log s) (he : (s : ℝ) * (Real.log s - 2) ≤ e) :
    W s j e ≤ (1 / 2) ^ s := by
  have hs1 : 1 ≤ s := by omega
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  set k := s - j with hkdef
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hks : (k : ℝ) / s ≤ 1 / 2 := by
    rw [div_le_iff₀ hs0]
    have : (2 * k : ℝ) ≤ s := by exact_mod_cast hk
    linarith
  have hks0 : 0 ≤ (k : ℝ) / s := by positivity
  have he0 : 0 ≤ e := by nlinarith
  have hl2 := Real.log_two_gt_d9
  -- X = a s j * (k/s)^e
  have hX0 : 0 ≤ a s j * ((k : ℝ) / s) ^ e := mul_nonneg (a_nonneg s j) (by positivity)
  have ha : a s j ≤ (k : ℝ) ^ s / s.factorial := by
    unfold a
    rw [← hkdef]
    have h := fact_mul_stirling_le s k
    have h' : ((k.factorial : ℝ) * Nat.stirlingSecond s k) ≤ (k : ℝ) ^ s := by exact_mod_cast h
    exact div_le_div_of_nonneg_right h' (by positivity)
  have hks_pow : (k : ℝ) ^ s = (s : ℝ) ^ s * ((k : ℝ) / s) ^ s := by
    rw [div_pow]; field_simp
  have h1 : (k : ℝ) ^ s / s.factorial ≤ Real.exp s * (1 / 2) ^ s := by
    rw [hks_pow]
    have hf : (s : ℝ) ^ s / s.factorial ≤ Real.exp s := Real.pow_div_factorial_le_exp _ hs0.le s
    have hp : ((k : ℝ) / s) ^ s ≤ (1 / 2) ^ s := pow_le_pow_left₀ hks0 hks s
    calc (s : ℝ) ^ s * ((k : ℝ) / s) ^ s / s.factorial
        = ((s : ℝ) ^ s / s.factorial) * ((k : ℝ) / s) ^ s := by ring
      _ ≤ Real.exp s * (1 / 2) ^ s :=
          mul_le_mul hf hp (by positivity) (Real.exp_pos _).le
  have h2 : ((k : ℝ) / s) ^ e ≤ Real.exp (-(e * Real.log 2)) := by
    have := Real.rpow_le_rpow hks0 hks he0
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 1 / 2)] at this
    have hl : Real.log (1 / 2) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [hl] at this
    calc ((k : ℝ) / s) ^ e ≤ Real.exp (-Real.log 2 * e) := this
      _ = Real.exp (-(e * Real.log 2)) := by ring_nf
  have hhalf : ((1 : ℝ) / 2) ^ s = Real.exp (-(s * Real.log 2)) := by
    rw [pow_eq_exp (1 / 2) (by norm_num) s, one_div, Real.log_inv]; ring_nf
  have hX : a s j * ((k : ℝ) / s) ^ e ≤ Real.exp (s - s * Real.log 2 - e * Real.log 2) := by
    calc a s j * ((k : ℝ) / s) ^ e
        ≤ (Real.exp s * (1 / 2) ^ s) * Real.exp (-(e * Real.log 2)) :=
          mul_le_mul (ha.trans h1) h2 (by positivity) (by positivity)
      _ = Real.exp (s - s * Real.log 2 - e * Real.log 2) := by
          rw [hhalf, ← Real.exp_add, ← Real.exp_add]; ring_nf
  unfold W
  have hcast : (((s - j : ℕ) : ℝ)) = (k : ℝ) := rfl
  rw [hcast]
  calc (a s j * ((k : ℝ) / s) ^ e) ^ 2
      ≤ (Real.exp (s - s * Real.log 2 - e * Real.log 2)) ^ 2 := pow_le_pow_left₀ hX0 hX 2
    _ = Real.exp (2 * (s - s * Real.log 2 - e * Real.log 2)) := by
        rw [← Real.exp_natCast_mul]; norm_num
    _ ≤ Real.exp (-(s * Real.log 2)) := by
        apply Real.exp_le_exp.mpr
        have h3 : (s : ℝ) * (Real.log s - 2) * Real.log 2 ≤ e * Real.log 2 :=
          mul_le_mul_of_nonneg_right he (by linarith)
        have h4 : (s : ℝ) * Real.log 2 ≤ (s : ℝ) * (Real.log s - 2) * Real.log 2 := by
          have : (s : ℝ) * Real.log 2 * 1 ≤ (s : ℝ) * Real.log 2 * (Real.log s - 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        nlinarith
    _ = (1 / 2) ^ s := hhalf.symm

/-- `m log m ≤ h(m) - 2m ≤ m log m + log m + 2`. -/
theorem E_bounds (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) * Real.log m ≤ hfun m - 2 * m ∧
      hfun m - 2 * m ≤ (m : ℝ) * Real.log m + Real.log m + 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set L := Real.log (1 + 1 / (m : ℝ)) with hL
  have hpos : 0 < 1 + 1 / (m : ℝ) := by positivity
  have hLup : L ≤ 1 / m := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have hLlo : 1 / ((m : ℝ) + 1) ≤ L := by
    have := Real.one_sub_inv_le_log_of_pos hpos
    have e : 1 - (1 + 1 / (m : ℝ))⁻¹ = 1 / ((m : ℝ) + 1) := by field_simp; ring
    linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hLlo
  have hE : hfun m - 2 * m = Real.log (m + 1) / L := by unfold hfun; ring
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hlog1 : Real.log m ≤ Real.log ((m : ℝ) + 1) := Real.log_le_log hm0 (by linarith)
  have hlogd : Real.log ((m : ℝ) + 1) = Real.log m + L := by
    rw [hL, ← Real.log_mul hm0.ne' hpos.ne']; congr 1; field_simp
  rw [hE]
  constructor
  · rw [le_div_iff₀ hL0]
    have : (m : ℝ) * L ≤ 1 := by rw [← le_div_iff₀' hm0]; exact hLup
    nlinarith
  · rw [div_le_iff₀ hL0]
    have h1 : ((m : ℝ) + 1) * L ≥ 1 := by
      rw [ge_iff_le, ← div_le_iff₀' (by positivity)]; exact hLlo
    have h2 : Real.log ((m : ℝ) + 1) ≤ Real.log m + 1 / m := by linarith
    have h3 : Real.log ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) * L * Real.log ((m : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_right h1 (le_trans hlogm hlog1)
      linarith
    have h4 : ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) ≤ (m : ℝ) * Real.log m + Real.log m + 2 := by
      have : ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) * (Real.log m + 1 / m) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      have e : ((m : ℝ) + 1) * (Real.log m + 1 / m) = (m : ℝ) * Real.log m + Real.log m + 1 + 1 / m := by
        field_simp; ring
      have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm0]; exact hm1
      linarith
    nlinarith

/-- `|m (((1+1/m)^d)^2 - 1) - 2d| ≤ (2|d| + 4 d²)/m` when `2|d| ≤ m`. -/
theorem rho_bound (m : ℕ) (hm : 1 ≤ m) (d : ℝ) (hd : 2 * |d| ≤ m) :
    |(m : ℝ) * (((1 + 1 / (m : ℝ)) ^ d) ^ 2 - 1) - 2 * d| ≤ (2 * |d| + 4 * d ^ 2) / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set L := Real.log (1 + 1 / (m : ℝ)) with hL
  have hpos : 0 < 1 + 1 / (m : ℝ) := by positivity
  have hLup : L ≤ 1 / m := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have hLlo : 1 / ((m : ℝ) + 1) ≤ L := by
    have := Real.one_sub_inv_le_log_of_pos hpos
    have e : 1 - (1 + 1 / (m : ℝ))⁻¹ = 1 / ((m : ℝ) + 1) := by field_simp; ring
    linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hLlo
  set x := 2 * d * L with hx
  have hρ : ((1 + 1 / (m : ℝ)) ^ d) ^ 2 = Real.exp x := by
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_natCast_mul, hx, ← hL]; ring_nf
  rw [hρ]
  have hxa : |x| ≤ 2 * |d| / m := by
    rw [hx, abs_mul, abs_mul, abs_of_pos hL0]
    norm_num
    calc 2 * |d| * L ≤ 2 * |d| * (1 / m) := mul_le_mul_of_nonneg_left hLup (by positivity)
      _ = 2 * |d| / m := by ring
  have hx1 : |x| ≤ 1 := by
    have : 2 * |d| / m ≤ 1 := by rw [div_le_one hm0]; exact hd
    linarith
  have hexp := Real.abs_exp_sub_one_sub_id_le hx1
  have hmL : |(m : ℝ) * L - 1| ≤ 1 / ((m : ℝ) + 1) := by
    rw [abs_le]; constructor
    · have : (m : ℝ) * (1 / ((m : ℝ) + 1)) ≤ (m : ℝ) * L := mul_le_mul_of_nonneg_left hLlo hm0.le
      have e : (m : ℝ) * (1 / ((m : ℝ) + 1)) = 1 - 1 / ((m : ℝ) + 1) := by field_simp; ring
      linarith
    · have : (m : ℝ) * L ≤ (m : ℝ) * (1 / m) := mul_le_mul_of_nonneg_left hLup hm0.le
      have e : (m : ℝ) * (1 / m) = 1 := by field_simp
      have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
      linarith
  have e : (m : ℝ) * (Real.exp x - 1) - 2 * d = (m : ℝ) * (Real.exp x - 1 - x) + 2 * d * ((m : ℝ) * L - 1) := by
    rw [hx]; ring
  rw [e]
  have t1 : |(m : ℝ) * (Real.exp x - 1 - x)| ≤ 4 * d ^ 2 / m := by
    rw [abs_mul, abs_of_pos hm0]
    have hx2 : x ^ 2 ≤ (2 * |d| / m) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxa 2
    calc (m : ℝ) * |Real.exp x - 1 - x| ≤ (m : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_left hexp hm0.le
      _ ≤ (m : ℝ) * (2 * |d| / m) ^ 2 := mul_le_mul_of_nonneg_left hx2 hm0.le
      _ = 4 * d ^ 2 / m := by rw [div_pow, mul_pow, sq_abs]; field_simp; ring
  have t2 : |2 * d * ((m : ℝ) * L - 1)| ≤ 2 * |d| / m := by
    rw [abs_mul, abs_mul]
    norm_num
    calc 2 * |d| * |(m : ℝ) * L - 1| ≤ 2 * |d| * (1 / ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hmL (by positivity)
      _ ≤ 2 * |d| * (1 / m) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact one_div_le_one_div_of_le hm0 (by linarith)
      _ = 2 * |d| / m := by ring
  calc |(m : ℝ) * (Real.exp x - 1 - x) + 2 * d * ((m : ℝ) * L - 1)|
      ≤ |(m : ℝ) * (Real.exp x - 1 - x)| + |2 * d * ((m : ℝ) * L - 1)| := abs_add_le _ _
    _ ≤ 4 * d ^ 2 / m + 2 * |d| / m := add_le_add t1 t2
    _ = (2 * |d| + 4 * d ^ 2) / m := by ring

end N00001
