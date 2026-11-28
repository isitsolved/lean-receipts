import N00001Lean.Ratio2

/-!
# Row `m+1` against row `m`, part 3: the exact identity and the combined bound

`W_ratio`: for `1 ≤ j`, `2j ≤ m`,
`|m (W_{m+1}(j) - W_m(j)) - 2j(ℓ+3) W_m(j)| ≤ 100000 (j⁴ ℓ⁴ / m) B_j`,
where `W_{m+1}` uses the exponent `η - 2` and `W_m` the exponent `η`.
-/

open Real Finset

namespace N00001

set_option maxHeartbeats 1000000 in
theorem W_succ_eq (k j : ℕ) (η : ℝ) (hk : 1 ≤ k) :
    W (k + j + 1) j (η - 2) = W (k + j) j η *
      ((Q (k + 1) j : ℝ) / Q k j *
        ((((k + 1 : ℕ) : ℝ) / ((k + j : ℕ) + 1 : ℝ)) / ((k : ℝ) / ((k + j : ℕ) : ℝ))) ^ η *
        ((((k + j : ℕ) : ℝ) + 1) / ((k : ℝ) + 1))) ^ 2 := by
  unfold W a
  have e1 : k + j + 1 - j = k + 1 := by omega
  have e2 : k + j - j = k := by omega
  rw [e1, e2]
  have hS1 : Nat.stirlingSecond (k + j + 1) (k + 1) = Q (k + 1) j := by
    unfold Q; congr 1; ring
  have hS0 : Nat.stirlingSecond (k + j) k = Q k j := rfl
  rw [hS1, hS0]
  have hK0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ0 : (0 : ℝ) < Q k j := by exact_mod_cast Q_pos k j hk
  set M : ℝ := ((k + j : ℕ) : ℝ) with hM
  have hM0 : 0 < M := by rw [hM]; push_cast; linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
  have hcastM1 : (((k + j + 1 : ℕ) : ℝ)) = M + 1 := by rw [hM]; push_cast; ring
  have hcastk1 : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcastM1, hcastk1]
  set b0 : ℝ := (k : ℝ) / M with hb0
  set b1 : ℝ := ((k : ℝ) + 1) / (M + 1) with hb1
  have hb00 : 0 < b0 := by positivity
  have hb10 : 0 < b1 := by positivity
  set w : ℝ := b1 / b0 with hw
  have hw0 : 0 < w := by positivity
  have hb1w : b1 = b0 * w := by rw [hw]; field_simp
  have hpow : b1 ^ (η - 2) = b0 ^ η * w ^ η / b1 ^ 2 := by
    rw [Real.rpow_sub hb10, Real.rpow_two, hb1w, Real.mul_rpow hb00.le hw0.le]
  rw [hpow]
  have hfk1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * k.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfM1 : ((k + j + 1).factorial : ℝ) = (M + 1) * (k + j).factorial := by
    rw [Nat.factorial_succ, hM]; push_cast; ring
  rw [hfk1, hfM1]
  have hfk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hfM : ((k + j).factorial : ℝ) ≠ 0 := by positivity
  have hb0η : b0 ^ η ≠ 0 := (Real.rpow_pos_of_pos hb00 η).ne'
  rw [hb1]
  field_simp

/-- `|(m+1)/(k+1) - 1 - j/m| ≤ 2 j²/m²` for `m = k + j`, `j ≤ k`. -/
theorem third_bounds (k j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    |(((k + j : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) - 1 - (j : ℝ) / ((k + j : ℕ) : ℝ)|
      ≤ 2 * (j : ℝ) ^ 2 / ((k + j : ℕ) : ℝ) ^ 2 := by
  have hJ1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hJK : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hc : (((k + j : ℕ) : ℝ)) = (k : ℝ) + j := by push_cast; ring
  rw [hc]
  have hK0 : (0 : ℝ) < k := by linarith
  have e : ((k : ℝ) + j + 1) / ((k : ℝ) + 1) - 1 - (j : ℝ) / ((k : ℝ) + j)
      = (j : ℝ) * (j - 1) / (((k : ℝ) + j) * ((k : ℝ) + 1)) := by
    field_simp; ring
  rw [e, abs_of_nonneg (by apply div_nonneg <;> nlinarith)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (j : ℝ) * (j - 1) ≤ (j : ℝ) ^ 2 := by nlinarith
  have h2 : ((k : ℝ) + j) ^ 2 ≤ 2 * (((k : ℝ) + j) * ((k : ℝ) + 1)) := by nlinarith
  calc (j : ℝ) * (j - 1) * ((k : ℝ) + j) ^ 2 ≤ (j : ℝ) ^ 2 * (2 * (((k : ℝ) + j) * ((k : ℝ) + 1))) := by
        apply mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 2 * (j : ℝ) ^ 2 * (((k : ℝ) + j) * ((k : ℝ) + 1)) := by ring

set_option maxHeartbeats 2000000 in
theorem W_ratio (m j : ℕ) (η : ℝ) (hj1 : 1 ≤ j) (hjm : 2 * j ≤ m)
    (hℓ : 2 ≤ Real.log m) (hη : |η - m * Real.log m| ≤ 3 * Real.log m)
    (hℓm : 8 * Real.log m ≤ m) :
    |(m : ℝ) * (W (m + 1) j (η - 2) - W m j η) - 2 * j * (Real.log m + 3) * W m j η|
      ≤ 100000 * ((j : ℝ) ^ 4 * Real.log m ^ 4 / m) * B j := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + j := ⟨m - j, by omega⟩
  have hjk : j ≤ k := by omega
  have hk : 1 ≤ k := by omega
  set M : ℝ := ((k + j : ℕ) : ℝ) with hM
  set ℓ := Real.log M with hℓdef
  set J : ℝ := (j : ℝ) with hJ
  have hJ1 : (1 : ℝ) ≤ J := by rw [hJ]; exact_mod_cast hj1
  have hJ0 : 0 ≤ J := by linarith
  have hM0 : 0 < M := by rw [hM]; push_cast; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hBj := B_pos j
  -- the two weights are bounded by B j
  have hηlo : M * (ℓ - 2) ≤ η := by
    have := (abs_le.mp hη).1; nlinarith
  have hWm0 : 0 ≤ W (k + j) j η := by unfold W; positivity
  have hWmB : W (k + j) j η ≤ B j := W_le_B (k + j) j η hjm hℓ hηlo
  have hW10 : 0 ≤ W (k + j + 1) j (η - 2) := by unfold W; positivity
  have hcast1 : (((k + j + 1 : ℕ) : ℝ)) = M + 1 := by rw [hM]; push_cast; ring
  have hlog1 : Real.log (M + 1) ≤ ℓ + 1 / M := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (M + 1) / M by positivity)
    rw [Real.log_div (by linarith) hM0.ne'] at h
    have : (M + 1) / M - 1 = 1 / M := by field_simp; ring
    linarith
  have hlog1' : ℓ ≤ Real.log (M + 1) := Real.log_le_log hM0 (by linarith)
  have h1M : 1 / M ≤ 1 := by rw [div_le_one hM0]; linarith
  have hW1B : W (k + j + 1) j (η - 2) ≤ B j := by
    apply W_le_B (k + j + 1) j (η - 2) (by omega)
    · rw [hcast1]; linarith
    · rw [hcast1]
      have h2 := (abs_le.mp hη).1
      have hM1 : 0 ≤ M + 1 := by linarith
      have h3 : (M + 1) * (Real.log (M + 1) - 2) ≤ (M + 1) * (ℓ + 1 / M - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hM1
      have e : (M + 1) * (ℓ + 1 / M - 2) = M * ℓ + ℓ + 1 + 1 / M - 2 * M - 2 := by
        field_simp; ring
      nlinarith
  -- powers
  have hJ4 : J ^ 4 * ℓ ^ 4 ≥ 1 := by
    have : (1 : ℝ) ≤ J ^ 4 := one_le_pow₀ hJ1
    have : (1 : ℝ) ≤ ℓ ^ 4 := one_le_pow₀ hℓ1
    nlinarith
  rcases le_or_gt (200 * (J ^ 2 * ℓ ^ 2)) M with hsmall | hbig
  · -- precise regime
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hJi : ((i : ℝ) + 1) = J := by rw [hJ]; push_cast; ring
    have hMi : (k : ℝ) + i + 1 = M := by rw [hM]; push_cast; ring
    have hJ2 : 1 ≤ J ^ 2 := by nlinarith
    have hℓ2 : 4 ≤ ℓ ^ 2 := by nlinarith
    have hJℓ2 : 4 * J ^ 2 ≤ J ^ 2 * ℓ ^ 2 := by nlinarith
    have hs : 4 * ((i : ℝ) + 1) ^ 2 ≤ (k : ℝ) + i + 1 := by rw [hJi, hMi]; nlinarith
    have hX := rQ_bounds k i hk hs
    rw [hJi, hMi] at hX
    have hY := wpow_bounds k (i + 1) η hj1 hjk hℓ hη (by rw [← hJ]; exact hsmall)
    rw [← hJ] at hY
    have hZ := third_bounds k (i + 1) hj1 hjk
    rw [← hJ] at hZ
    set c : ℝ := J * ℓ / M with hc
    have hc0 : 0 ≤ c := by positivity
    have hJl1 : 1 ≤ J * ℓ := by nlinarith
    have hJlsq : J * ℓ ≤ J ^ 2 * ℓ ^ 2 := by nlinarith
    have hc8 : c ≤ 1 / 8 := by
      rw [hc, div_le_iff₀ hM0]; nlinarith
    have hp : |2 * J / M| ≤ c := by
      rw [abs_of_nonneg (by positivity), hc]
      exact div_le_div_of_nonneg_right (by nlinarith) hM0.le
    have hq : |J * ℓ / M| ≤ c := by rw [abs_of_nonneg (by positivity)]
    have hr : |J / M| ≤ c := by
      rw [abs_of_nonneg (by positivity), hc]
      exact div_le_div_of_nonneg_right (by nlinarith) hM0.le
    have he1 : 12 * J ^ 3 / M ^ 2 ≤ c := by
      rw [hc, div_le_div_iff₀ (by positivity) hM0]
      have h12 : 12 * J ^ 2 ≤ M := by nlinarith
      have h0 : 0 ≤ J * M := by positivity
      calc 12 * J ^ 3 * M = J * M * (12 * J ^ 2) := by ring
        _ ≤ J * M * M := mul_le_mul_of_nonneg_left h12 h0
        _ ≤ J * M * M * ℓ := by nlinarith [mul_nonneg h0 hM0.le]
        _ = J * ℓ * M ^ 2 := by ring
    have he2 : 17 * J ^ 2 * ℓ ^ 2 / M ^ 2 ≤ c := by
      rw [hc, div_le_div_iff₀ (by positivity) hM0]
      have h17 : 17 * (J * ℓ) ≤ M := by nlinarith
      have h0 : 0 ≤ J * ℓ * M := by positivity
      calc 17 * J ^ 2 * ℓ ^ 2 * M = J * ℓ * M * (17 * (J * ℓ)) := by ring
        _ ≤ J * ℓ * M * M := mul_le_mul_of_nonneg_left h17 h0
        _ = J * ℓ * M ^ 2 := by ring
    have he3 : 2 * J ^ 2 / M ^ 2 ≤ c := by
      rw [hc, div_le_div_iff₀ (by positivity) hM0]
      have h2 : 2 * J ≤ M := by nlinarith
      have h0 : 0 ≤ J * M := by positivity
      calc 2 * J ^ 2 * M = J * M * (2 * J) := by ring
        _ ≤ J * M * M := mul_le_mul_of_nonneg_left h2 h0
        _ ≤ J * M * M * ℓ := by nlinarith [mul_nonneg h0 hM0.le]
        _ = J * ℓ * M ^ 2 := by ring
    have hN := near_one _ _ _ _ _ _ _ _ _ c hX hY hZ hp hq hr he1 he2 he3 hc8
    rw [W_succ_eq k (i + 1) η hk]
    set T := (Q (k + 1) (i + 1) : ℝ) / Q k (i + 1) *
        ((((k + 1 : ℕ) : ℝ) / ((k + (i + 1) : ℕ) + 1 : ℝ)) / ((k : ℝ) / ((k + (i + 1) : ℕ) : ℝ))) ^ η *
        ((((k + (i + 1) : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) with hT
    have hσ : 2 * (2 * J / M + J * ℓ / M + J / M) * M = 2 * J * (ℓ + 3) := by
      field_simp; ring
    have hLHS : M * (W (k + (i + 1)) (i + 1) η * T ^ 2 - W (k + (i + 1)) (i + 1) η)
        - 2 * J * (ℓ + 3) * W (k + (i + 1)) (i + 1) η
        = W (k + (i + 1)) (i + 1) η * M * (T ^ 2 - 1 - 2 * (2 * J / M + J * ℓ / M + J / M)) := by
      rw [← hσ]; ring
    rw [hLHS, abs_mul, abs_mul, abs_of_nonneg hWm0, abs_of_pos hM0]
    have hbound : M * (4 * (12 * J ^ 3 / M ^ 2 + 17 * J ^ 2 * ℓ ^ 2 / M ^ 2 + 2 * J ^ 2 / M ^ 2)
        + 61 * c ^ 2) ≤ 100000 * (J ^ 4 * ℓ ^ 4 / M) := by
      have e : M * (4 * (12 * J ^ 3 / M ^ 2 + 17 * J ^ 2 * ℓ ^ 2 / M ^ 2 + 2 * J ^ 2 / M ^ 2)
          + 61 * c ^ 2) = (48 * J ^ 3 + 68 * (J ^ 2 * ℓ ^ 2) + 8 * J ^ 2 + 61 * (J ^ 2 * ℓ ^ 2)) / M := by
        rw [hc]; field_simp; ring
      rw [e, div_le_iff₀ hM0]
      have hJ3 : J ^ 3 ≤ J ^ 4 * ℓ ^ 4 := by
        have h3 : J ^ 3 ≤ J ^ 4 := pow_le_pow_right₀ hJ1 (by norm_num)
        have h4 : J ^ 4 ≤ J ^ 4 * ℓ ^ 4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hℓ1)
        linarith
      have hJ22 : J ^ 2 * ℓ ^ 2 ≤ J ^ 4 * ℓ ^ 4 := by
        have h1 : 1 ≤ J ^ 2 * ℓ ^ 2 := by nlinarith
        nlinarith
      have hJ2' : J ^ 2 ≤ J ^ 4 * ℓ ^ 4 := by nlinarith
      have e2 : 100000 * (J ^ 4 * ℓ ^ 4 / M) * M = 100000 * (J ^ 4 * ℓ ^ 4) := by field_simp
      rw [e2]
      linarith
    calc W (k + (i + 1)) (i + 1) η * M * |T ^ 2 - 1 - 2 * (2 * J / M + J * ℓ / M + J / M)|
        ≤ B (i + 1) * M * (4 * (12 * J ^ 3 / M ^ 2 + 17 * J ^ 2 * ℓ ^ 2 / M ^ 2 + 2 * J ^ 2 / M ^ 2)
          + 61 * c ^ 2) := by
          rw [mul_assoc, mul_assoc]
          apply mul_le_mul hWmB _ (by positivity) hBj.le
          exact mul_le_mul_of_nonneg_left hN hM0.le
      _ = B (i + 1) * (M * (4 * (12 * J ^ 3 / M ^ 2 + 17 * J ^ 2 * ℓ ^ 2 / M ^ 2 + 2 * J ^ 2 / M ^ 2)
          + 61 * c ^ 2)) := by ring
      _ ≤ B (i + 1) * (100000 * (J ^ 4 * ℓ ^ 4 / M)) := mul_le_mul_of_nonneg_left hbound hBj.le
      _ = 100000 * (J ^ 4 * ℓ ^ 4 / M) * B (i + 1) := by ring
  · -- crude regime
    have h1 : |M * (W (k + j + 1) j (η - 2) - W (k + j) j η) - 2 * J * (ℓ + 3) * W (k + j) j η|
        ≤ (2 * M + 2 * J * (ℓ + 3)) * B j := by
      have hA := mul_le_mul_of_nonneg_left hW1B hM0.le
      have hB2 := mul_le_mul_of_nonneg_left hWmB hM0.le
      have hC := mul_nonneg hM0.le hW10
      have hD := mul_nonneg hM0.le hWm0
      have hE := mul_le_mul_of_nonneg_left hWmB (show (0:ℝ) ≤ 2 * J * (ℓ + 3) by positivity)
      have hF := mul_nonneg (show (0:ℝ) ≤ 2 * J * (ℓ + 3) by positivity) hWm0
      rw [abs_le]; constructor <;> nlinarith
    refine h1.trans ?_
    apply mul_le_mul_of_nonneg_right _ hBj.le
    have hM2 : M * M ≤ 40000 * (J ^ 4 * ℓ ^ 4) := by
      have h0 : M * M < (200 * (J ^ 2 * ℓ ^ 2)) * (200 * (J ^ 2 * ℓ ^ 2)) :=
        mul_lt_mul'' hbig hbig hM0.le hM0.le
      nlinarith
    have hJl : 2 * J * (ℓ + 3) * M ≤ 1000 * (J ^ 4 * ℓ ^ 4) := by
      have h5 : 2 * J * (ℓ + 3) ≤ 5 * (J * ℓ) := by nlinarith
      have h5' : 2 * J * (ℓ + 3) * M ≤ 5 * (J * ℓ) * (200 * (J ^ 2 * ℓ ^ 2)) := by
        apply mul_le_mul h5 hbig.le hM0.le (by positivity)
      have h33 : J ^ 3 * ℓ ^ 3 ≤ J ^ 4 * ℓ ^ 4 := by
        have h1' : 1 ≤ J * ℓ := by nlinarith
        have h34 : (J * ℓ) ^ 3 ≤ (J * ℓ) ^ 4 := pow_le_pow_right₀ h1' (by norm_num)
        rw [mul_pow, mul_pow] at h34; exact h34
      nlinarith
    rw [show 100000 * (J ^ 4 * ℓ ^ 4 / M) = 100000 * (J ^ 4 * ℓ ^ 4) / M by ring,
      le_div_iff₀ hM0]
    nlinarith

end N00001
