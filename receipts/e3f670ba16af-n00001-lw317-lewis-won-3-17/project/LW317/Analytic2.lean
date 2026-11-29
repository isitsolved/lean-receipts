import LW317.Analytic1

/-!
# Rows `m+1` against `m`, term by term

`U_j = a(m+1,j) ((m+1-j)/(m+1))^(e-2)`, `V_j = a(m,j) ((m-j)/m)^e`; `W (m+1) j (e-2) = U_j²`, `W m j e = V_j²`.
For `1 ≤ j`, `4j ≤ m`: `U_j ≤ V_j exp(c_j)`, `c_j = (8/3) j²/m + (4/3) e j/m² + (4/3) j/m`, hence
`W (m+1) j (e-2) - W m j e ≤ 2 c_j W (m+1) j (e-2)`.
-/

open Real Finset

namespace LW317

open N00001

theorem one_add_le_exp_of {t b : ℝ} (h : t ≤ b) : 1 + t ≤ Real.exp b := by
  have := Real.add_one_le_exp t
  have := Real.exp_le_exp.mpr h
  linarith

/-- `a(m+1,j) ≤ a(m,j) X^j (m+1-j)/(m+1)`, `X = m(m+1)/((m-j)(m+1-j))`. -/
theorem a_succ_le (m j : ℕ) (hj : j < m) :
    a (m + 1) j ≤ a m j * (((m : ℝ) * (m + 1)) / (((m : ℝ) - j) * ((m : ℝ) + 1 - j))) ^ j *
      (((m : ℝ) + 1 - j) / ((m : ℝ) + 1)) := by
  rw [a_eq (m + 1) j (by omega), a_eq m j hj.le]
  have hjm : (j : ℝ) < m := by exact_mod_cast hj
  have hc1 : ((m - j : ℕ) : ℝ) = (m : ℝ) - j := by rw [Nat.cast_sub hj.le]
  have hc2 : ((m + 1 - j : ℕ) : ℝ) = (m : ℝ) + 1 - j := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hD : (0 : ℝ) < (m.descFactorial j : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hj.le
  have hdd : ((m + 1 - j : ℕ) : ℝ) * ((m + 1).descFactorial j : ℝ) = ((m : ℝ) + 1) * (m.descFactorial j : ℝ) := by
    exact_mod_cast Nat.succ_descFactorial m j
  rw [hc2] at hdd
  have hp : (0 : ℝ) < (m : ℝ) + 1 - j := by linarith
  have hD' : ((m + 1).descFactorial j : ℝ) = ((m : ℝ) + 1) * (m.descFactorial j : ℝ) / ((m : ℝ) + 1 - j) := by
    field_simp; linarith
  have hQu := Q_upper (m + 1 - j) j
  have hQl := Q_lower (m - j) j
  have hsum : ((m + 1 - j + j : ℕ) : ℝ) = (m : ℝ) + 1 := by rw [Nat.sub_add_cancel (by omega)]; push_cast; ring
  rw [hsum, show (m : ℝ) + 1 - 1 = m by ring] at hQu
  rw [hc1] at hQl
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  have hmj : (0 : ℝ) < (m : ℝ) - j := by linarith
  set X := ((m : ℝ) * (m + 1)) / (((m : ℝ) - j) * ((m : ℝ) + 1 - j)) with hX
  have hX0 : 0 ≤ X := by positivity
  have hid : ((m : ℝ) + 1) * m / 2 = ((m : ℝ) - j) * ((m : ℝ) - j + 1) / 2 * X := by
    rw [hX]; field_simp; ring
  have hQ' : (Q (m + 1 - j) j : ℝ) ≤ (Q (m - j) j : ℝ) * X ^ j := by
    have h1 : (Q (m + 1 - j) j : ℝ) * j.factorial ≤ (Q (m - j) j : ℝ) * j.factorial * X ^ j := by
      calc (Q (m + 1 - j) j : ℝ) * j.factorial ≤ (((m : ℝ) + 1) * m / 2) ^ j := hQu
        _ = (((m : ℝ) - j) * ((m : ℝ) - j + 1) / 2) ^ j * X ^ j := by rw [hid, mul_pow]
        _ ≤ (Q (m - j) j : ℝ) * j.factorial * X ^ j :=
            mul_le_mul_of_nonneg_right hQl (pow_nonneg hX0 j)
    have : (Q (m + 1 - j) j : ℝ) * j.factorial ≤ ((Q (m - j) j : ℝ) * X ^ j) * j.factorial := by
      linarith [show (Q (m - j) j : ℝ) * j.factorial * X ^ j = ((Q (m - j) j : ℝ) * X ^ j) * j.factorial by ring]
    exact le_of_mul_le_mul_right this hf
  rw [hD']
  have e1 : (Q (m + 1 - j) j : ℝ) / (((m : ℝ) + 1) * (m.descFactorial j : ℝ) / ((m : ℝ) + 1 - j))
      = (Q (m + 1 - j) j : ℝ) * (((m : ℝ) + 1 - j) / ((m : ℝ) + 1)) / (m.descFactorial j : ℝ) := by
    field_simp
  have e2 : (Q (m - j) j : ℝ) / (m.descFactorial j : ℝ) * X ^ j * (((m : ℝ) + 1 - j) / ((m : ℝ) + 1))
      = (Q (m - j) j : ℝ) * X ^ j * (((m : ℝ) + 1 - j) / ((m : ℝ) + 1)) / (m.descFactorial j : ℝ) := by
    ring
  rw [e1, e2]
  apply div_le_div_of_nonneg_right _ hD.le
  exact mul_le_mul_of_nonneg_right hQ' (by positivity)

/-- The scalar powers: `p^(e-2) = q^e Y^e ((m+1)/(m+1-j))²`. -/
theorem P_eq (m j : ℕ) (hj : j < m) (e : ℝ) :
    ((((m + 1 - j : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ))) ^ (e - 2) =
      ((((m - j : ℕ) : ℝ)) / (m : ℝ)) ^ e *
        ((((m : ℝ) + 1 - j) * m) / (((m : ℝ) + 1) * ((m : ℝ) - j))) ^ e *
        (((m : ℝ) + 1) / ((m : ℝ) + 1 - j)) ^ 2 := by
  have hjm : (j : ℝ) < m := by exact_mod_cast hj
  have hc1 : ((m - j : ℕ) : ℝ) = (m : ℝ) - j := by rw [Nat.cast_sub hj.le]
  have hc2 : ((m + 1 - j : ℕ) : ℝ) = (m : ℝ) + 1 - j := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc1, hc2]; push_cast
  have hm0 : (0 : ℝ) < m := by linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
  have hmj : (0 : ℝ) < (m : ℝ) - j := by linarith
  have hp : (0 : ℝ) < (m : ℝ) + 1 - j := by linarith
  have hpq : ((m : ℝ) + 1 - j) / ((m : ℝ) + 1) =
      (((m : ℝ) - j) / m) * ((((m : ℝ) + 1 - j) * m) / (((m : ℝ) + 1) * ((m : ℝ) - j))) := by
    field_simp
  rw [Real.rpow_sub (by positivity), Real.rpow_two, hpq,
    Real.mul_rpow (by positivity) (by positivity)]
  rw [← hpq]
  field_simp

/-- `U_j ≤ V_j exp(c_j)` in squared form, for `1 ≤ j`, `4j ≤ m`, `e ≥ 0`. -/
theorem W_diff_le (m j : ℕ) (hm : 4 ≤ m) (hj1 : 1 ≤ j) (hj : 4 * j ≤ m) (e : ℝ) (he : 0 ≤ e) :
    W (m + 1) j (e - 2) - W m j e ≤
      2 * ((8 / 3) * (j : ℝ) ^ 2 / m + (4 / 3) * e * j / (m : ℝ) ^ 2 + (4 / 3) * j / m) *
        W (m + 1) j (e - 2) := by
  have hjm : j < m := by omega
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjr4 : 4 * (j : ℝ) ≤ m := by exact_mod_cast hj
  have hm0 : (0 : ℝ) < m := by linarith
  have hmj : (0 : ℝ) < (m : ℝ) - j := by linarith
  have hp : (0 : ℝ) < (m : ℝ) + 1 - j := by linarith
  set X := ((m : ℝ) * (m + 1)) / (((m : ℝ) - j) * ((m : ℝ) + 1 - j)) with hX
  set Y := (((m : ℝ) + 1 - j) * m) / (((m : ℝ) + 1) * ((m : ℝ) - j)) with hY
  set Z := ((m : ℝ) + 1) / ((m : ℝ) + 1 - j) with hZ
  set U := a (m + 1) j * ((((m + 1 - j : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ))) ^ (e - 2) with hU
  set V := a m j * ((((m - j : ℕ) : ℝ)) / (m : ℝ)) ^ e with hV
  have hW1 : W (m + 1) j (e - 2) = U ^ 2 := rfl
  have hW2 : W m j e = V ^ 2 := rfl
  have hq0 : 0 ≤ ((((m - j : ℕ) : ℝ)) / (m : ℝ)) ^ e := by positivity
  have hV0 : 0 ≤ V := mul_nonneg (a_nonneg _ _) hq0
  have hU0 : 0 ≤ U := mul_nonneg (a_nonneg _ _) (by positivity)
  -- exponential bounds
  have bX : X ≤ Real.exp ((8 / 3) * j / m) := by
    have e1 : X = (1 + j / ((m : ℝ) - j)) * (1 + j / ((m : ℝ) + 1 - j)) := by
      rw [hX]; field_simp; ring
    have t1 : (j : ℝ) / ((m : ℝ) - j) ≤ (4 / 3) * j / m := by
      rw [div_le_div_iff₀ hmj hm0]; nlinarith
    have t2 : (j : ℝ) / ((m : ℝ) + 1 - j) ≤ (4 / 3) * j / m := by
      rw [div_le_div_iff₀ hp hm0]; nlinarith
    rw [e1, show (8 / 3) * (j : ℝ) / m = (4 / 3) * j / m + (4 / 3) * j / m by ring, Real.exp_add]
    exact mul_le_mul (one_add_le_exp_of t1) (one_add_le_exp_of t2) (by positivity) (Real.exp_pos _).le
  have bY : Y ≤ Real.exp ((4 / 3) * j / (m : ℝ) ^ 2) := by
    have e1 : Y = 1 + j / (((m : ℝ) + 1) * ((m : ℝ) - j)) := by rw [hY]; field_simp; ring
    rw [e1]; apply one_add_le_exp_of
    have hq : (3 / 4) * (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) * ((m : ℝ) - j) := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ j by positivity)]
  have bZ : Z ≤ Real.exp ((4 / 3) * j / m) := by
    have e1 : Z = 1 + j / ((m : ℝ) + 1 - j) := by rw [hZ]; field_simp; ring
    rw [e1]; apply one_add_le_exp_of
    rw [div_le_div_iff₀ hp hm0]; nlinarith
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have bXj : X ^ j ≤ Real.exp ((8 / 3) * (j : ℝ) ^ 2 / m) := by
    calc X ^ j ≤ (Real.exp ((8 / 3) * j / m)) ^ j := pow_le_pow_left₀ hX0 bX j
      _ = Real.exp ((8 / 3) * (j : ℝ) ^ 2 / m) := by rw [← Real.exp_natCast_mul]; ring_nf
  have bYe : Y ^ e ≤ Real.exp ((4 / 3) * e * j / (m : ℝ) ^ 2) := by
    calc Y ^ e ≤ (Real.exp ((4 / 3) * j / (m : ℝ) ^ 2)) ^ e := Real.rpow_le_rpow hY0 bY he
      _ = Real.exp ((4 / 3) * e * j / (m : ℝ) ^ 2) := by rw [← Real.exp_mul]; ring_nf
  set c := (8 / 3) * (j : ℝ) ^ 2 / m + (4 / 3) * e * j / (m : ℝ) ^ 2 + (4 / 3) * j / m with hc
  have hc0 : 0 ≤ c := by positivity
  -- U ≤ V exp c
  have hUV : U ≤ V * Real.exp c := by
    have ha := a_succ_le m j hjm
    have hP := P_eq m j hjm e
    rw [← hY] at hP
    have hpz : (((m : ℝ) + 1 - j) / ((m : ℝ) + 1)) * (((m : ℝ) + 1) / ((m : ℝ) + 1 - j)) ^ 2
        = ((m : ℝ) + 1) / ((m : ℝ) + 1 - j) := by
      field_simp
    have hpe0 : 0 ≤ ((((m + 1 - j : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ))) ^ (e - 2) := by positivity
    have step : U ≤ V * (X ^ j * Y ^ e * Z) := by
      rw [hU, hV]
      calc a (m + 1) j * ((((m + 1 - j : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ))) ^ (e - 2)
          ≤ (a m j * X ^ j * (((m : ℝ) + 1 - j) / ((m : ℝ) + 1))) *
              ((((m + 1 - j : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ))) ^ (e - 2) :=
            mul_le_mul_of_nonneg_right ha hpe0
        _ = a m j * ((((m - j : ℕ) : ℝ)) / (m : ℝ)) ^ e * (X ^ j * Y ^ e *
              ((((m : ℝ) + 1 - j) / ((m : ℝ) + 1)) * (((m : ℝ) + 1) / ((m : ℝ) + 1 - j)) ^ 2)) := by
            rw [hP]; ring
        _ = a m j * ((((m - j : ℕ) : ℝ)) / (m : ℝ)) ^ e * (X ^ j * Y ^ e * Z) := by rw [hpz]
    have hYe0 : 0 ≤ Y ^ e := by positivity
    have h2 : X ^ j * Y ^ e * Z ≤ Real.exp c := by
      rw [hc, Real.exp_add, Real.exp_add]
      exact mul_le_mul (mul_le_mul bXj bYe hYe0 (Real.exp_pos _).le) bZ (by positivity) (by positivity)
    exact step.trans (mul_le_mul_of_nonneg_left h2 hV0)
  -- square it
  have h1 : U * Real.exp (-c) ≤ V := by
    calc U * Real.exp (-c) ≤ V * Real.exp c * Real.exp (-c) :=
          mul_le_mul_of_nonneg_right hUV (Real.exp_pos (-c)).le
      _ = V := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have h2 : U ^ 2 * Real.exp (-(2 * c)) ≤ V ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, ← Real.exp_natCast_mul] at this
    convert this using 3; ring
  have h3 : 1 - 2 * c ≤ Real.exp (-(2 * c)) := by linarith [Real.add_one_le_exp (-(2 * c))]
  rw [hW1, hW2]
  nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg U)]

end LW317
