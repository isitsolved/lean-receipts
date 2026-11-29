import N00001Lean.TermBounds

/-!
# Row `m+1` against row `m`

Coordinates: `m = k + j` (so the column is `k = m - j`), `j = i + 1`.
`rQ k i = Q (k+1) (i+1) / Q k (i+1) = S(m+1, k+1) / S(m, k)`.
-/

open Real Finset

namespace N00001

theorem Q_pos (k j : ℕ) (hk : 1 ≤ k) : 0 < Q k j := stirling_pos (k + j) k hk (by omega)

/-- Bernoulli in the form we use: `1 - n x ≤ (1-x)^n` for `x ≤ 2`. -/
theorem bern (x : ℝ) (hx : x ≤ 2) (n : ℕ) : 1 - n * x ≤ (1 - x) ^ n := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x by linarith) n
  rw [show (1 : ℝ) + -x = 1 - x by ring] at this
  linarith

set_option maxHeartbeats 1000000 in
/-- `|rQ - 1 - 2j/m| ≤ 12 j³/m²` when `4 j² ≤ m`, with `m = k + i + 1`, `j = i + 1`. -/
theorem rQ_bounds (k i : ℕ) (hk : 1 ≤ k) (hs : 4 * ((i : ℝ) + 1) ^ 2 ≤ (k : ℝ) + i + 1) :
    |(Q (k + 1) (i + 1) : ℝ) / Q k (i + 1) - 1 - 2 * ((i : ℝ) + 1) / ((k : ℝ) + i + 1)|
      ≤ 12 * ((i : ℝ) + 1) ^ 3 / ((k : ℝ) + i + 1) ^ 2 := by
  set K : ℝ := (k : ℝ) with hK
  set J : ℝ := (i : ℝ) + 1 with hJ
  set M : ℝ := K + J with hM
  have hMeq : (k : ℝ) + i + 1 = M := by rw [hM, hK, hJ]; ring
  rw [hMeq]
  have hK1 : (1 : ℝ) ≤ K := by rw [hK]; exact_mod_cast hk
  have hJ1 : (1 : ℝ) ≤ J := by rw [hJ]; linarith [(i.cast_nonneg : (0:ℝ) ≤ i)]
  have hM0 : 0 < M := by linarith
  have hs' : 4 * J ^ 2 ≤ M := by rw [← hMeq]; exact hs
  -- the recurrence
  have hrec : (Q (k + 1) (i + 1) : ℝ) = (K + 1) * Q (k + 1) i + Q k (i + 1) := by
    rw [Q_succ]; push_cast; ring
  have hB0 : (0 : ℝ) < Q k (i + 1) := by exact_mod_cast Q_pos k (i + 1) hk
  have hratio : (Q (k + 1) (i + 1) : ℝ) / Q k (i + 1) - 1
      = (K + 1) * Q (k + 1) i / Q k (i + 1) := by
    rw [hrec]; field_simp; ring
  rw [show (Q (k + 1) (i + 1) : ℝ) / Q k (i + 1) - 1 - 2 * J / M
      = (K + 1) * Q (k + 1) i / Q k (i + 1) - 2 * J / M by rw [← hratio]]
  -- bounds on the two Q's
  have hfi : (0 : ℝ) < i.factorial := by positivity
  have hfi1 : ((i + 1).factorial : ℝ) = J * i.factorial := by
    rw [Nat.factorial_succ]; push_cast; rw [hJ]
  have hAup : (Q (k + 1) i : ℝ) * i.factorial ≤ (M ^ 2 / 2) ^ i := by
    have h := Q_upper (k + 1) i
    have hc : (((k + 1 + i : ℕ) : ℝ)) = M := by rw [hM, hK, hJ]; push_cast; ring
    rw [hc] at h
    refine h.trans (pow_le_pow_left₀ ?_ (by nlinarith) i)
    nlinarith
  have hAlo : (K ^ 2 / 2) ^ i ≤ (Q (k + 1) i : ℝ) * i.factorial := by
    have h := Q_lower (k + 1) i
    have hc : (((k + 1 : ℕ) : ℝ)) = K + 1 := by rw [hK]; push_cast; ring
    rw [hc] at h
    exact le_trans (pow_le_pow_left₀ (by positivity) (by nlinarith) i) h
  have hBup : (Q k (i + 1) : ℝ) * ((i + 1).factorial) ≤ (M ^ 2 / 2) ^ (i + 1) := by
    have h := Q_upper k (i + 1)
    have hc : (((k + (i + 1) : ℕ) : ℝ)) = M := by rw [hM, hK, hJ]; push_cast; ring
    rw [hc] at h
    refine h.trans (pow_le_pow_left₀ ?_ (by nlinarith) (i + 1))
    nlinarith
  have hBlo : (K ^ 2 / 2) ^ (i + 1) ≤ (Q k (i + 1) : ℝ) * ((i + 1).factorial) := by
    have h := Q_lower k (i + 1)
    rw [← hK] at h
    exact le_trans (pow_le_pow_left₀ (by positivity) (by nlinarith) (i + 1)) h
  rw [hfi1] at hBup hBlo
  -- x = J/M, K = M (1 - x)
  set x : ℝ := J / M with hx
  have hKx : K = M * (1 - x) := by rw [hx, hM]; field_simp; ring
  have hx0 : 0 ≤ x := by positivity
  have hJx : J * x = J ^ 2 / M := by rw [hx]; ring
  have hJx4 : 4 * (J * x) ≤ 1 := by
    rw [hJx, ← mul_div_assoc, div_le_one hM0]; linarith
  have hx1 : x ≤ 1 / 4 := by nlinarith
  have hKpos : 0 < K := by linarith
  have h1x : 0 < 1 - x := by linarith
  -- main quantity
  set R : ℝ := (K + 1) * Q (k + 1) i / Q k (i + 1) with hR
  have hJx' : J = M * x := by rw [hx]; field_simp
  have hJf : 0 < J * i.factorial := mul_pos (by linarith) hfi
  have hA' : (Q (k + 1) i : ℝ) ≤ (M ^ 2 / 2) ^ i / i.factorial := by
    rw [le_div_iff₀ hfi]; exact hAup
  have hA'' : (K ^ 2 / 2) ^ i / i.factorial ≤ (Q (k + 1) i : ℝ) := by
    rw [div_le_iff₀ hfi]; exact hAlo
  have hB' : (K ^ 2 / 2) ^ (i + 1) / (J * i.factorial) ≤ (Q k (i + 1) : ℝ) := by
    rw [div_le_iff₀ hJf]; exact hBlo
  have hB'' : (Q k (i + 1) : ℝ) ≤ (M ^ 2 / 2) ^ (i + 1) / (J * i.factorial) := by
    rw [le_div_iff₀ hJf]; exact hBup
  have hL0 : 0 < (K ^ 2 / 2) ^ (i + 1) / (J * i.factorial) :=
    div_pos (pow_pos (by nlinarith) _) hJf
  have hR_up : R ≤ (K + 1) * ((M ^ 2 / 2) ^ i / i.factorial) /
      ((K ^ 2 / 2) ^ (i + 1) / (J * i.factorial)) := by
    rw [hR]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hA' (by linarith)) hL0 hB'
  have hR_lo : K * ((K ^ 2 / 2) ^ i / i.factorial) /
      ((M ^ 2 / 2) ^ (i + 1) / (J * i.factorial)) ≤ R := by
    rw [hR]
    exact div_le_div₀ (by positivity)
      (mul_le_mul (by linarith) hA'' (by positivity) (by linarith)) hB0 hB''
  have hpow_up : (K + 1) * ((M ^ 2 / 2) ^ i / i.factorial) /
      ((K ^ 2 / 2) ^ (i + 1) / (J * i.factorial))
      = (2 * J / M) * ((1 - x) + 1 / M) / (1 - x) ^ (2 * (i + 1)) := by
    have hxne : x ≠ 0 := by rw [hx]; positivity
    clear_value R
    set t := 1 - x with ht
    have htne : t ≠ 0 := h1x.ne'
    rw [hKx, hJx']
    field_simp
    ring
  have hpow_lo : K * ((K ^ 2 / 2) ^ i / i.factorial) /
      ((M ^ 2 / 2) ^ (i + 1) / (J * i.factorial))
      = (2 * J / M) * (1 - x) ^ (2 * (i + 1) - 1) := by
    have : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
    have hxne : x ≠ 0 := by rw [hx]; positivity
    clear_value R
    set t := 1 - x with ht
    have htne : t ≠ 0 := h1x.ne'
    rw [this, hKx, hJx']
    field_simp
    ring
  rw [hpow_up] at hR_up; rw [hpow_lo] at hR_lo
  have hJi : ((i + 1 : ℕ) : ℝ) = J := by rw [hJ]; push_cast; ring
  have hb_hi : 1 - 2 * (J * x) ≤ (1 - x) ^ (2 * (i + 1)) := by
    have := bern x (by linarith) (2 * (i + 1))
    push_cast at this; rw [← hJ] at this; linarith
  have hb_lo : 1 - 2 * (J * x) ≤ (1 - x) ^ (2 * (i + 1) - 1) := by
    have := bern x (by linarith) (2 * (i + 1) - 1)
    have hc : (((2 * (i + 1) - 1 : ℕ)) : ℝ) ≤ 2 * J := by
      rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega]; push_cast; rw [hJ]; linarith
    nlinarith
  have hJM : J / M ≤ J * x := by
    rw [hJx]; exact div_le_div_of_nonneg_right (by nlinarith) hM0.le
  have h1M : 1 / M ≤ J * x := by
    rw [hJx]; exact div_le_div_of_nonneg_right (by nlinarith) hM0.le
  have hM4 : (4 : ℝ) ≤ M := by nlinarith
  rw [abs_le]; constructor
  · -- lower
    have h2JM : 0 ≤ 2 * J / M := by positivity
    have : (2 * J / M) * (1 - 2 * (J * x)) ≤ R :=
      le_trans (mul_le_mul_of_nonneg_left hb_lo h2JM) hR_lo
    have e : (2 * J / M) * (1 - 2 * (J * x)) = 2 * J / M - 4 * J ^ 3 / M ^ 2 := by
      rw [hJx]; field_simp; ring
    have : 4 * J ^ 3 / M ^ 2 ≤ 12 * J ^ 3 / M ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity); nlinarith [pow_pos (by linarith : (0:ℝ) < J) 3]
    linarith
  · -- upper: R ≤ (2J/M)(1 + 1/M)(1 + 4 J x) ≤ 2J/M + 12 J³/M²
    have hden : 1 / 2 ≤ (1 - x) ^ (2 * (i + 1)) := by linarith
    have hpos : 0 < (1 - x) ^ (2 * (i + 1)) := by linarith
    have hinv : ((1 - x) + 1 / M) / (1 - x) ^ (2 * (i + 1)) ≤ 1 + 6 * (J * x) := by
      rw [div_le_iff₀ hpos]
      have : (1 + 6 * (J * x)) * (1 - 2 * (J * x)) ≤ (1 + 6 * (J * x)) * (1 - x) ^ (2 * (i + 1)) :=
        mul_le_mul_of_nonneg_left hb_hi (by positivity)
      nlinarith
    have h2JM : 0 ≤ 2 * J / M := by positivity
    have : R ≤ (2 * J / M) * (1 + 6 * (J * x)) := by
      calc R ≤ (2 * J / M) * ((1 - x) + 1 / M) / (1 - x) ^ (2 * (i + 1)) := hR_up
        _ = (2 * J / M) * (((1 - x) + 1 / M) / (1 - x) ^ (2 * (i + 1))) := by ring
        _ ≤ (2 * J / M) * (1 + 6 * (J * x)) := mul_le_mul_of_nonneg_left hinv h2JM
    have e : (2 * J / M) * (1 + 6 * (J * x)) = 2 * J / M + 12 * J ^ 3 / M ^ 2 := by
      rw [hJx]; field_simp; ring
    linarith

end N00001
