import N00001Lean.Tail

/-!
# Lewis–Won Conjecture 3.17, rows `m ≥ 128`: the exponent and the diagonal factor

At `t = h(m-1)` the exponent of row `m` is `η = h(m-1) - 2m = log m / log(1+1/(m-1)) - 2`.
With `d = h(m) - h(m-1)` and `ρ = (1+1/m)^(-d)` (the diagonal ratio of `diff_eq_G`),
`ρ⁻² - 1 ≥ (2/m)(8/3 + η/m)`.
-/

open Real Finset

namespace LW317

open N00001

theorem log128_lt : Real.log 128 < 4.8521 := by
  have h := Real.log_two_lt_d9
  have e : Real.log 128 = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
  rw [e]; linarith

/-- `log m ≤ (m - 31)/16` for `m ≥ 128`. -/
theorem log_le_lin (m : ℝ) (hm : 128 ≤ m) : 16 * Real.log m + 31 ≤ m := by
  have h1 : Real.log (m / 128) ≤ m / 128 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by linarith) (by norm_num)] at h1
  have := log128_lt
  nlinarith

theorem three_le_log (m : ℝ) (hm : 128 ≤ m) : 3 ≤ Real.log m := by
  have he : Real.exp 3 < 21 := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]
    have h0 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith [pow_le_pow_left₀ h0.le h.le 3]
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

/-- `L1 = log(1 + 1/(m-1)) ∈ [1/m, 1/(m-1)]`. -/
theorem L1_bounds (m : ℝ) (hm : 2 ≤ m) :
    1 / m ≤ Real.log (1 + 1 / (m - 1)) ∧ Real.log (1 + 1 / (m - 1)) ≤ 1 / (m - 1) := by
  have hm1 : 0 < m - 1 := by linarith
  have hpos : 0 < 1 + 1 / (m - 1) := by positivity
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hpos
    have e : 1 - (1 + 1 / (m - 1))⁻¹ = 1 / m := by field_simp; ring
    linarith
  · have := Real.log_le_sub_one_of_pos hpos; linarith

/-- The exponent `η(m) = log m / log(1+1/(m-1)) - 2`. -/
noncomputable def eta (m : ℕ) : ℝ := Real.log m / Real.log (1 + 1 / ((m : ℝ) - 1)) - 2

theorem hfun_pred (m : ℕ) (hm : 2 ≤ m) : hfun (m - 1) - 2 * m = eta m := by
  unfold hfun eta
  have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [this]
  ring_nf

theorem eta_bounds (m : ℕ) (hm : 2 ≤ m) :
    ((m : ℝ) - 1) * Real.log m - 2 ≤ eta m ∧ eta m ≤ (m : ℝ) * Real.log m - 2 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨h1, h2⟩ := L1_bounds (m : ℝ) hm2
  have hL0 : 0 < Real.log (1 + 1 / ((m : ℝ) - 1)) := lt_of_lt_of_le (by positivity) h1
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  unfold eta
  constructor
  · have : ((m : ℝ) - 1) * Real.log m ≤ Real.log m / Real.log (1 + 1 / ((m : ℝ) - 1)) := by
      rw [le_div_iff₀ hL0]
      have : ((m : ℝ) - 1) * Real.log (1 + 1 / ((m : ℝ) - 1)) ≤ 1 := by
        have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
        have e : ((m : ℝ) - 1) * (1 / ((m : ℝ) - 1)) = 1 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ (m : ℝ) - 1 by linarith)]
      nlinarith
    linarith
  · have : Real.log m / Real.log (1 + 1 / ((m : ℝ) - 1)) ≤ (m : ℝ) * Real.log m := by
      rw [div_le_iff₀ hL0]
      have : 1 ≤ (m : ℝ) * Real.log (1 + 1 / ((m : ℝ) - 1)) := by
        have e : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ m by linarith)]
      nlinarith
    linarith

theorem eta_nonneg (m : ℕ) (hm : 128 ≤ m) : 2 ≤ eta m := by
  have hm' : (128 : ℝ) ≤ m := by exact_mod_cast hm
  have := (eta_bounds m (by omega)).1
  have := three_le_log (m : ℝ) hm'
  nlinarith

/-- The diagonal factor: with `d = h(m) - h(m-1)`, `d log(1+1/m) ≥ (1/m)(8/3 + η/m)`. -/
theorem d_log_lower (m : ℕ) (hm : 128 ≤ m) :
    (1 / (m : ℝ)) * (8 / 3 + eta m / m) ≤ (hfun m - hfun (m - 1)) * Real.log (1 + 1 / (m : ℝ)) := by
  have hm' : (128 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set L := Real.log (1 + 1 / (m : ℝ)) with hL
  set L1 := Real.log (1 + 1 / ((m : ℝ) - 1)) with hL1
  have hpos : 0 < 1 + 1 / (m : ℝ) := by positivity
  have hLlo : 1 / ((m : ℝ) + 1) ≤ L := by
    have := Real.one_sub_inv_le_log_of_pos hpos
    have e : 1 - (1 + 1 / (m : ℝ))⁻¹ = 1 / ((m : ℝ) + 1) := by field_simp; ring
    linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hLlo
  obtain ⟨h1, _⟩ := L1_bounds (m : ℝ) (by linarith)
  have hL10 : 0 < L1 := lt_of_lt_of_le (by positivity) h1
  have heta := eta_nonneg m hm
  -- log(m+1) = log m + L, and log m = (η+2) L1
  have hlogm1 : Real.log ((m : ℝ) + 1) = Real.log m + L := by
    rw [hL, ← Real.log_mul hm0.ne' hpos.ne']; congr 1; field_simp
  have hlogm : Real.log m = (eta m + 2) * L1 := by
    unfold eta; rw [← hL1]; field_simp; ring
  -- L1 - L = -log(1 - 1/m²) ≥ 1/m²
  have hdiff : 1 / (m : ℝ) ^ 2 ≤ L1 - L := by
    have hq : 0 < 1 - 1 / (m : ℝ) ^ 2 := by
      have : 1 / (m : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      linarith
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    have hm1p : 0 < 1 + 1 / ((m : ℝ) - 1) := by
      have : 0 < (m : ℝ) - 1 := by linarith
      positivity
    have h3 : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hq' : (1 + 1 / ((m : ℝ) - 1)) / (1 + 1 / (m : ℝ)) = (1 - 1 / (m : ℝ) ^ 2)⁻¹ := by
      field_simp; ring
    have e : L1 - L = -Real.log (1 - 1 / (m : ℝ) ^ 2) := by
      rw [hL1, hL, ← Real.log_div hm1p.ne' hpos.ne', hq', Real.log_inv]
    rw [e]
    have := Real.log_le_sub_one_of_pos hq
    linarith
  have hd : (hfun m - hfun (m - 1)) * L = eta m * (L1 - L) + 2 * L1 + L := by
    have hpred := hfun_pred m (by omega)
    have hh : hfun m = 2 * m + Real.log ((m : ℝ) + 1) / L := by unfold hfun; rw [hL]
    have e2 : hfun (m - 1) = eta m + 2 * m := by linarith
    rw [hh, e2]
    field_simp
    rw [hlogm1, hlogm]; ring
  rw [hd]
  have t1 : eta m * (1 / (m : ℝ) ^ 2) ≤ eta m * (L1 - L) := mul_le_mul_of_nonneg_left hdiff (by linarith)
  have t2 : 2 / (m : ℝ) + 1 / ((m : ℝ) + 1) ≤ 2 * L1 + L := by
    have : 2 * (1 / (m : ℝ)) ≤ 2 * L1 := by linarith
    have e : 2 * (1 / (m : ℝ)) = 2 / m := by ring
    linarith
  have t3 : 8 / (3 * (m : ℝ)) ≤ 2 / (m : ℝ) + 1 / ((m : ℝ) + 1) := by
    rw [div_add_div _ _ hm0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e : (1 / (m : ℝ)) * (8 / 3 + eta m / m) = eta m * (1 / (m : ℝ) ^ 2) + 8 / (3 * (m : ℝ)) := by
    field_simp; ring
  rw [e]; linarith

/-- `ρ⁻² - 1 ≥ (2/m)(8/3 + η/m)`, `ρ = (1+1/m)^(-d)`. -/
theorem rho_inv_lower (m : ℕ) (hm : 128 ≤ m) :
    (2 / (m : ℝ)) * (8 / 3 + eta m / m) ≤
      (((1 + 1 / (m : ℝ)) ^ (-(hfun m - hfun (m - 1)))) ^ 2)⁻¹ - 1 := by
  have hpos : 0 < 1 + 1 / (m : ℝ) := by positivity
  set d := hfun m - hfun (m - 1)
  have e : (((1 + 1 / (m : ℝ)) ^ (-d)) ^ 2)⁻¹ = Real.exp (2 * (d * Real.log (1 + 1 / (m : ℝ)))) := by
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_natCast_mul, ← Real.exp_neg]; ring_nf
  rw [e]
  have h := d_log_lower m hm
  have := Real.add_one_le_exp (2 * (d * Real.log (1 + 1 / (m : ℝ))))
  have e2 : (2 / (m : ℝ)) * (8 / 3 + eta m / m) = 2 * ((1 / (m : ℝ)) * (8 / 3 + eta m / m)) := by ring
  rw [e2]; linarith

end LW317
