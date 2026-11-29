import N00001Lean.Weights

/-!
# Per-term bounds for the weights `W s j e`

* `W_le_B`: for `2j ≤ s` and `e ≥ s (log s - 2)`, `W s j e ≤ B j = 64^j / j!^2`.
* `W_near_pi`: for `1 ≤ j`, `2j ≤ m` and `|η - m log m| ≤ 3 log m`,
  `|W m j η - π_j| ≤ 112 (log m / m) j^2 B j`, where `π_j = 1/(4^j j!^2)`.
-/

open Real Finset

namespace N00001

noncomputable def piw (j : ℕ) : ℝ := 1 / (4 ^ j * (j.factorial : ℝ) ^ 2)
noncomputable def B (j : ℕ) : ℝ := 64 ^ j / (j.factorial : ℝ) ^ 2

theorem piw_pos (j : ℕ) : 0 < piw j := by unfold piw; positivity
theorem B_pos (j : ℕ) : 0 < B j := by unfold B; positivity

theorem piw_le_B (j : ℕ) : piw j ≤ B j := by
  unfold piw B
  have hf : (0 : ℝ) < (j.factorial : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ (by positivity) hf, one_mul]
  have h1 : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ 64 ^ j := one_le_pow₀ (by norm_num)
  nlinarith [mul_le_mul h1 h2 zero_le_one (by positivity)]

theorem a_eq (m j : ℕ) (hj : j ≤ m) :
    a m j = (Q (m - j) j : ℝ) / (m.descFactorial j : ℝ) := by
  unfold a Q
  rw [Nat.sub_add_cancel hj]
  have h2 : ((m - j).factorial : ℝ) * (m.descFactorial j) = m.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hj
  have hD : (0 : ℝ) < (m.descFactorial j : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hj
  rw [← h2]
  have : ((m - j).factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem a_nonneg (m j : ℕ) : 0 ≤ a m j := by unfold a; positivity

theorem descF_bounds (m j : ℕ) :
    (((m - j : ℕ) : ℝ)) ^ j ≤ (m.descFactorial j : ℝ) ∧ (m.descFactorial j : ℝ) ≤ (m : ℝ) ^ j := by
  constructor
  · have h := Nat.pow_sub_le_descFactorial m j
    have h' : (m - j) ^ j ≤ (m + 1 - j) ^ j := Nat.pow_le_pow_left (by omega) j
    exact_mod_cast h'.trans h
  · exact_mod_cast Nat.descFactorial_le_pow m j

/-- `(m-j)^(2j) ≤ a m j * 2^j * j! * m^j`. -/
theorem a_lower (m j : ℕ) (hj : j ≤ m) :
    (((m - j : ℕ) : ℝ)) ^ (2 * j) ≤ a m j * 2 ^ j * j.factorial * (m : ℝ) ^ j := by
  rw [a_eq m j hj]
  obtain ⟨hD1, hD2⟩ := descF_bounds m j
  have hD : (0 : ℝ) < (m.descFactorial j : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hj
  have hQ := Q_lower (m - j) j
  set u : ℝ := ((m - j : ℕ) : ℝ) with hu
  have hu0 : 0 ≤ u := Nat.cast_nonneg _
  have hQ2 : u ^ (2 * j) ≤ (Q (m - j) j : ℝ) * j.factorial * 2 ^ j := by
    have : u ^ (2 * j) ≤ (u * (u + 1) / 2) ^ j * 2 ^ j := by
      rw [← mul_pow, pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith
    calc u ^ (2 * j) ≤ (u * (u + 1) / 2) ^ j * 2 ^ j := this
      _ ≤ (Q (m - j) j : ℝ) * j.factorial * 2 ^ j := by gcongr
  have hm0 : (0 : ℝ) ≤ (m : ℝ) ^ j := by positivity
  have key : u ^ (2 * j) * (m.descFactorial j : ℝ) ≤
      (Q (m - j) j : ℝ) * j.factorial * 2 ^ j * (m : ℝ) ^ j :=
    mul_le_mul hQ2 hD2 hD.le (by positivity)
  have : (Q (m - j) j : ℝ) / (m.descFactorial j : ℝ) * 2 ^ j * j.factorial * (m : ℝ) ^ j
      = (Q (m - j) j : ℝ) * j.factorial * 2 ^ j * (m : ℝ) ^ j / (m.descFactorial j : ℝ) := by
    field_simp
  rw [this, le_div_iff₀ hD]
  exact key

/-- `a m j * 2^j * j! * (m-j)^j ≤ m^(2j)`. -/
theorem a_upper (m j : ℕ) (hj : j ≤ m) :
    a m j * 2 ^ j * j.factorial * (((m - j : ℕ) : ℝ)) ^ j ≤ (m : ℝ) ^ (2 * j) := by
  rw [a_eq m j hj]
  obtain ⟨hD1, hD2⟩ := descF_bounds m j
  have hD : (0 : ℝ) < (m.descFactorial j : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hj
  have hQ := Q_upper (m - j) j
  rw [Nat.sub_add_cancel hj] at hQ
  have hm1 : ((m : ℝ) * ((m : ℝ) - 1) / 2) ^ j * 2 ^ j ≤ (m : ℝ) ^ (2 * j) := by
    rw [← mul_pow, pow_mul]
    apply pow_le_pow_left₀
    · rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h
        nlinarith
    · nlinarith [(m.cast_nonneg : (0:ℝ) ≤ m)]
  have hQ2 : (Q (m - j) j : ℝ) * j.factorial * 2 ^ j ≤ (m : ℝ) ^ (2 * j) :=
    le_trans (by gcongr) hm1
  have key : (Q (m - j) j : ℝ) * j.factorial * 2 ^ j * (((m - j : ℕ) : ℝ)) ^ j ≤
      (m : ℝ) ^ (2 * j) * (m.descFactorial j : ℝ) :=
    mul_le_mul hQ2 hD1 (by positivity) (by positivity)
  have : (Q (m - j) j : ℝ) / (m.descFactorial j : ℝ) * 2 ^ j * j.factorial *
        (((m - j : ℕ) : ℝ)) ^ j
      = (Q (m - j) j : ℝ) * j.factorial * 2 ^ j * (((m - j : ℕ) : ℝ)) ^ j /
        (m.descFactorial j : ℝ) := by
    field_simp
  rw [this, div_le_iff₀ hD]
  exact key

/-- `x^j = exp (j log x)` for `x > 0`. -/
theorem pow_eq_exp (x : ℝ) (hx : 0 < x) (j : ℕ) : x ^ j = Real.exp (j * Real.log x) := by
  rw [Real.exp_natCast_mul, Real.exp_log hx]

/-- Crude majorant: `W s j e ≤ 64^j / j!^2` when `2j ≤ s`, `2 ≤ log s`, `e ≥ s (log s - 2)`. -/
theorem W_le_B (s j : ℕ) (e : ℝ) (hjs : 2 * j ≤ s) (hs : 2 ≤ Real.log s)
    (he : (s : ℝ) * (Real.log s - 2) ≤ e) : W s j e ≤ B j := by
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; norm_num at hs
    · exact h
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hj : j ≤ s := by omega
  -- a s j ≤ s^j / j!
  have ha : a s j * j.factorial ≤ (s : ℝ) ^ j := by
    have h := a_upper s j hj
    have hsj : (s : ℝ) / 2 ≤ ((s - j : ℕ) : ℝ) := by
      have : ((s - j : ℕ) : ℝ) = (s : ℝ) - j := by push_cast [Nat.cast_sub hj]; ring
      rw [this]
      have : (2 * j : ℝ) ≤ s := by exact_mod_cast hjs
      linarith
    have hp : ((s : ℝ) / 2) ^ j ≤ (((s - j : ℕ) : ℝ)) ^ j := pow_le_pow_left₀ (by positivity) hsj j
    have h2 : a s j * 2 ^ j * j.factorial * ((s : ℝ) / 2) ^ j ≤ (s : ℝ) ^ (2 * j) :=
      le_trans (mul_le_mul_of_nonneg_left hp (by have := a_nonneg s j; positivity)) h
    have h3 : a s j * 2 ^ j * j.factorial * ((s : ℝ) / 2) ^ j
        = a s j * j.factorial * (s : ℝ) ^ j := by
      rw [div_pow]; field_simp
    rw [h3, pow_mul, sq, mul_pow] at h2
    have hsj0 : (0 : ℝ) < (s : ℝ) ^ j := by positivity
    exact le_of_mul_le_mul_right h2 hsj0
  -- base^e ≤ exp(-j log s + 2j)
  set x : ℝ := (j : ℝ) / s with hx
  have hbase : (((s - j : ℕ) : ℝ) / s) = 1 - x := by
    rw [hx]; push_cast [Nat.cast_sub hj]; field_simp
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ hs0]
    have : (2 * j : ℝ) ≤ s := by exact_mod_cast hjs
    linarith
  have he0 : 0 ≤ e := le_trans (by nlinarith) he
  have hb : (((s - j : ℕ) : ℝ) / s) ^ e ≤ Real.exp (-(j * Real.log s) + 2 * j) := by
    rw [hbase, Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.mpr
    have hlog : Real.log (1 - x) ≤ -x := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)
      linarith
    have h1 : Real.log (1 - x) * e ≤ -x * e := mul_le_mul_of_nonneg_right hlog he0
    have h2 : -x * e ≤ -x * ((s : ℝ) * (Real.log s - 2)) := by nlinarith
    have h3 : -x * ((s : ℝ) * (Real.log s - 2)) = -(j * Real.log s) + 2 * j := by
      rw [hx]; field_simp; ring
    linarith
  -- combine
  have hprod : a s j * (((s - j : ℕ) : ℝ) / s) ^ e ≤ Real.exp (2 * j) / j.factorial := by
    have hf : (0 : ℝ) < j.factorial := by positivity
    have hsj : (s : ℝ) ^ j = Real.exp (j * Real.log s) := pow_eq_exp s hs0 j
    have hbn : 0 ≤ (((s - j : ℕ) : ℝ) / s) ^ e := by positivity
    calc a s j * (((s - j : ℕ) : ℝ) / s) ^ e
        ≤ ((s : ℝ) ^ j / j.factorial) * Real.exp (-(j * Real.log s) + 2 * j) := by
          apply mul_le_mul _ hb hbn (by positivity)
          rw [le_div_iff₀ hf]; exact ha
      _ = Real.exp (2 * j) / j.factorial := by
          rw [hsj, Real.exp_add]
          have : Real.exp (j * Real.log s) * Real.exp (-(j * Real.log s)) = 1 := by
            rw [← Real.exp_add]; simp
          field_simp
          nlinarith [this]
  unfold W B
  have hnn : 0 ≤ a s j * (((s - j : ℕ) : ℝ) / s) ^ e := mul_nonneg (a_nonneg s j) (by positivity)
  calc (a s j * (((s - j : ℕ) : ℝ) / s) ^ e) ^ 2
      ≤ (Real.exp (2 * j) / j.factorial) ^ 2 := pow_le_pow_left₀ hnn hprod 2
    _ = Real.exp 4 ^ j / (j.factorial : ℝ) ^ 2 := by
        rw [div_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
        congr 2; ring
    _ ≤ 64 ^ j / (j.factorial : ℝ) ^ 2 := by
        gcongr
        have h1 := Real.exp_one_lt_d9
        have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h4]
        have : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
        linarith [show (2.7182818286 : ℝ) ^ 4 ≤ 64 by norm_num]

/-- `log (1-x) ∈ [-x - 2x², -x]` for `0 ≤ x ≤ 1/2`. -/
theorem log_one_sub_bounds (x : ℝ) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -x - 2 * x ^ 2 ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -x := by
  have hpos : 0 < 1 - x := by linarith
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hpos
    have : -x - 2 * x ^ 2 ≤ 1 - (1 - x)⁻¹ := by
      rw [show 1 - (1 - x)⁻¹ = -x / (1 - x) by field_simp; ring]
      rw [le_div_iff₀ hpos]
      nlinarith [sq_nonneg x]
    linarith
  · have := Real.log_le_sub_one_of_pos hpos
    linarith

set_option maxHeartbeats 1000000 in
/-- Precise comparison of `W m j η` with `π_j`. -/
theorem W_near_pi (m j : ℕ) (η : ℝ) (hj1 : 1 ≤ j) (hjm : 2 * j ≤ m)
    (hℓ : 2 ≤ Real.log m) (hη : |η - m * Real.log m| ≤ 3 * Real.log m)
    (hℓm : 3 * Real.log m ≤ m) :
    |W m j η - piw j| ≤ 112 * (Real.log m / m) * j ^ 2 * B j := by
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hj : j ≤ m := by omega
  set ℓ := Real.log m with hℓdef
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  set Y : ℝ := 7 * ℓ * (j : ℝ) ^ 2 / m with hY
  have hY0 : 0 ≤ Y := by positivity
  have hBpos := B_pos j
  have hpiB := piw_le_B j
  have hW0 : 0 ≤ W m j η := by unfold W; positivity
  have hηlo : (m : ℝ) * (ℓ - 2) ≤ η := by
    have := (abs_le.mp hη).1
    nlinarith
  have hWB : W m j η ≤ B j := W_le_B m j η hjm hℓ hηlo
  have hgoal : 112 * (ℓ / m) * j ^ 2 * B j = 16 * Y * B j := by rw [hY]; ring
  rw [hgoal]
  rcases le_or_gt Y (1 / 8) with hYs | hYb
  swap
  · -- crude regime
    rw [abs_le]; constructor <;> nlinarith [piw_pos j]
  -- precise regime
  set x : ℝ := (j : ℝ) / m with hx
  have hbase : (((m - j : ℕ) : ℝ) / m) = 1 - x := by
    rw [hx]; push_cast [Nat.cast_sub hj]; field_simp
  have hx0 : 0 ≤ x := by positivity
  have hjx : (j : ℝ) * x = (j : ℝ) ^ 2 / m := by rw [hx]; ring
  have hjx2 : 2 * ((j : ℝ) * x) ≤ Y := by
    rw [hjx, hY]
    have h0 : (0 : ℝ) ≤ (j : ℝ) ^ 2 / m := by positivity
    have : 2 * ((j : ℝ) ^ 2 / m) ≤ 7 * ℓ * ((j : ℝ) ^ 2 / m) := by nlinarith
    calc 2 * ((j : ℝ) ^ 2 / m) ≤ 7 * ℓ * ((j : ℝ) ^ 2 / m) := this
      _ = 7 * ℓ * (j : ℝ) ^ 2 / m := by ring
  have hjxs : (j : ℝ) * x ≤ 1 / 16 := by linarith
  have hx1 : x ≤ 1 / 2 := by nlinarith
  -- α
  set α : ℝ := a m j * 2 ^ j * j.factorial / (m : ℝ) ^ j with hα
  have hmj : (0 : ℝ) < (m : ℝ) ^ j := by positivity
  have hcast : (((m - j : ℕ) : ℝ)) = (m : ℝ) * (1 - x) := by
    rw [hx]; push_cast [Nat.cast_sub hj]; field_simp
  have h2pow : (m : ℝ) ^ (2 * j) = (m : ℝ) ^ j * (m : ℝ) ^ j := by rw [two_mul, pow_add]
  have hα_lo : (1 - x) ^ (2 * j) ≤ α := by
    have h := a_lower m j hj
    rw [hcast, mul_pow, h2pow] at h
    rw [hα, le_div_iff₀ hmj]
    have hA : 0 ≤ a m j * 2 ^ j * j.factorial := by have := a_nonneg m j; positivity
    nlinarith [pow_nonneg (show (0:ℝ) ≤ 1 - x by linarith) (2 * j)]
  have hα_hi : α * (1 - x) ^ j ≤ 1 := by
    have h := a_upper m j hj
    rw [hcast, mul_pow, h2pow] at h
    rw [hα, div_mul_eq_mul_div, div_le_one hmj]
    have hA : 0 ≤ a m j * 2 ^ j * j.factorial := by have := a_nonneg m j; positivity
    nlinarith [pow_nonneg (show (0:ℝ) ≤ 1 - x by linarith) j]
  have hb2 : 1 - 2 * ((j : ℝ) * x) ≤ (1 - x) ^ (2 * j) := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x by linarith) (2 * j)
    push_cast at this
    rw [show (1 : ℝ) + -x = 1 - x by ring] at this
    linarith
  have hb1 : 1 - (j : ℝ) * x ≤ (1 - x) ^ j := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x by linarith) j
    rw [show (1 : ℝ) + -x = 1 - x by ring] at this
    linarith
  have hα1 : |α - 1| ≤ Y := by
    rw [abs_le]; constructor
    · linarith
    · have : α ≤ 1 + 2 * ((j : ℝ) * x) := by
        by_contra hc
        rw [not_le] at hc
        have : (1 + 2 * ((j : ℝ) * x)) * (1 - (j : ℝ) * x) ≤ α * (1 - x) ^ j := by
          apply mul_le_mul hc.le hb1 (by linarith) (by linarith)
        nlinarith
      linarith
  -- β
  set θ : ℝ := (j : ℝ) * ℓ + Real.log (1 - x) * η with hθ
  obtain ⟨hl1, hl2⟩ := log_one_sub_bounds x hx0 hx1
  have hη0 : 0 ≤ η := le_trans (by nlinarith) hηlo
  have hηhi : η ≤ (m : ℝ) * ℓ + 3 * ℓ := by linarith [(abs_le.mp hη).2]
  have hηlo' : (m : ℝ) * ℓ - 3 * ℓ ≤ η := by linarith [(abs_le.mp hη).1]
  have hxm : x * m = j := by rw [hx]; field_simp
  have hjm' : (j : ℝ) / m ≤ (j : ℝ) ^ 2 / m := div_le_div_of_nonneg_right hjj hm0.le
  have hθ1 : |θ| ≤ Y := by
    rw [abs_le]; constructor
    · have h1 : (-x - 2 * x ^ 2) * η ≤ Real.log (1 - x) * η :=
        mul_le_mul_of_nonneg_right hl1 hη0
      have h2 : (j : ℝ) * ℓ - x * η ≥ -(3 * ℓ * x) := by
        have : x * η ≤ x * ((m : ℝ) * ℓ + 3 * ℓ) := mul_le_mul_of_nonneg_left hηhi hx0
        have e : x * ((m : ℝ) * ℓ + 3 * ℓ) = (j : ℝ) * ℓ + 3 * ℓ * x := by
          rw [show (j : ℝ) = x * m from hxm.symm]; ring
        linarith
      have h3 : 2 * x ^ 2 * η ≤ 4 * ℓ * (j : ℝ) ^ 2 / m := by
        have h3a : 2 * x ^ 2 * η ≤ 2 * x ^ 2 * ((m : ℝ) * ℓ + 3 * ℓ) :=
          mul_le_mul_of_nonneg_left hηhi (by positivity)
        have e : 2 * x ^ 2 * ((m : ℝ) * ℓ + 3 * ℓ) = 2 * ℓ * (j : ℝ) ^ 2 / m * (1 + 3 / m) := by
          rw [hx]; field_simp
        have h3m : 3 / (m : ℝ) ≤ 1 := by
          rw [div_le_one hm0]; linarith
        have h3b : 2 * ℓ * (j : ℝ) ^ 2 / m * (1 + 3 / m) ≤ 2 * ℓ * (j : ℝ) ^ 2 / m * 2 := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have e2 : 2 * ℓ * (j : ℝ) ^ 2 / m * 2 = 4 * ℓ * (j : ℝ) ^ 2 / m := by ring
        linarith
      have h4 : 3 * ℓ * x ≤ 3 * ℓ * (j : ℝ) ^ 2 / m := by
        rw [hx]
        have : 3 * ℓ * ((j : ℝ) / m) ≤ 3 * ℓ * ((j : ℝ) ^ 2 / m) :=
          mul_le_mul_of_nonneg_left hjm' (by positivity)
        calc 3 * ℓ * ((j : ℝ) / m) ≤ 3 * ℓ * ((j : ℝ) ^ 2 / m) := this
          _ = 3 * ℓ * (j : ℝ) ^ 2 / m := by ring
      have h5 : Y = 3 * ℓ * (j : ℝ) ^ 2 / m + 4 * ℓ * (j : ℝ) ^ 2 / m := by rw [hY]; ring
      have h6 : θ = (j : ℝ) * ℓ + Real.log (1 - x) * η := hθ
      have h7 : (-x - 2 * x ^ 2) * η = -(x * η) - 2 * x ^ 2 * η := by ring
      linarith
    · have h1 : Real.log (1 - x) * η ≤ -x * η := mul_le_mul_of_nonneg_right hl2 hη0
      have h2 : -x * η ≤ -x * ((m : ℝ) * ℓ - 3 * ℓ) := by nlinarith
      have h3 : (j : ℝ) * ℓ + -x * ((m : ℝ) * ℓ - 3 * ℓ) = 3 * ℓ * x := by
        rw [show (j : ℝ) = x * m from hxm.symm]; ring
      have h4 : 3 * ℓ * x ≤ Y := by
        rw [hY, hx]
        have : 3 * ℓ * ((j : ℝ) / m) ≤ 7 * ℓ * ((j : ℝ) ^ 2 / m) := by
          have : 0 ≤ (j : ℝ) / m := by positivity
          nlinarith
        calc 3 * ℓ * ((j : ℝ) / m) ≤ 7 * ℓ * ((j : ℝ) ^ 2 / m) := this
          _ = 7 * ℓ * (j : ℝ) ^ 2 / m := by ring
      have h6 : θ = (j : ℝ) * ℓ + Real.log (1 - x) * η := hθ
      linarith
  set β : ℝ := Real.exp θ with hβ
  have hβ1 : |β - 1| ≤ 2 * Y := by
    have := Real.abs_exp_sub_one_le (show |θ| ≤ 1 by linarith)
    linarith
  -- W = π α² β²
  have hWeq : W m j η = piw j * (α * β) ^ 2 := by
    unfold W piw
    have hb : (((m - j : ℕ) : ℝ) / m) ^ η = Real.exp (Real.log (1 - x) * η) := by
      rw [hbase, Real.rpow_def_of_pos (by linarith)]
    have hmexp : (m : ℝ) ^ j = Real.exp ((j : ℝ) * ℓ) := pow_eq_exp m hm0 j
    have hβ' : β = (m : ℝ) ^ j * Real.exp (Real.log (1 - x) * η) := by
      rw [hβ, hθ, Real.exp_add, hmexp]
    rw [hb, hβ', hα]
    have hf : (j.factorial : ℝ) ≠ 0 := by positivity
    have hmj' : (m : ℝ) ^ j ≠ 0 := hmj.ne'
    field_simp
    have h4 : ((2 : ℝ) ^ j) ^ 2 = 4 ^ j := by rw [← pow_mul, pow_mul']; norm_num
    rw [h4]
  -- conclude
  have hαβ : |(α * β) ^ 2 - 1| ≤ 10 * Y := by
    obtain ⟨ha1, ha2⟩ := abs_le.mp hα1
    obtain ⟨hb1', hb2'⟩ := abs_le.mp hβ1
    have hp1 : 1 - 3 * Y ≤ α * β := by nlinarith
    have hp2 : α * β ≤ 1 + 3 * Y + 2 * Y ^ 2 := by nlinarith
    have hq : α * β ≤ 1 + 13 / 4 * Y := by nlinarith
    have h13 : (0 : ℝ) ≤ 1 - 3 * Y := by linarith
    have hlo2 : (1 - 3 * Y) ^ 2 ≤ (α * β) ^ 2 := pow_le_pow_left₀ h13 hp1 2
    have hhi2 : (α * β) ^ 2 ≤ (1 + 13 / 4 * Y) ^ 2 := pow_le_pow_left₀ (by linarith) hq 2
    rw [abs_le]; constructor
    · nlinarith
    · nlinarith
  rw [hWeq]
  have : |piw j * (α * β) ^ 2 - piw j| = piw j * |(α * β) ^ 2 - 1| := by
    rw [show piw j * (α * β) ^ 2 - piw j = piw j * ((α * β) ^ 2 - 1) by ring, abs_mul,
      abs_of_pos (piw_pos j)]
  rw [this]
  calc piw j * |(α * β) ^ 2 - 1| ≤ piw j * (10 * Y) :=
        mul_le_mul_of_nonneg_left hαβ (piw_pos j).le
    _ ≤ B j * (16 * Y) := by apply mul_le_mul hpiB (by linarith) (by positivity) hBpos.le
    _ = 16 * Y * B j := by ring

end N00001
