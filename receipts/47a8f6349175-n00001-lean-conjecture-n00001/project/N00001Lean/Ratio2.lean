import N00001Lean.Ratio

/-!
# Row `m+1` against row `m`, part 2

* `near_one`: second-order control of `(XYZ)^2` near `1`;
* `wpow_bounds`: `w^η = 1 + jℓ/m + O(j²ℓ²/m²)` for `w = ((k+1)/(m+1)) / (k/m)`;
* `W_succ_eq`: `W (m+1) j (η-2) = W m j η * (rQ * w^η * (m+1)/(k+1))^2`, `m = k + j`.
-/

open Real Finset

namespace N00001

theorem near_one (X Y Z p q r e1 e2 e3 c : ℝ)
    (h1 : |X - 1 - p| ≤ e1) (h2 : |Y - 1 - q| ≤ e2) (h3 : |Z - 1 - r| ≤ e3)
    (hp : |p| ≤ c) (hq : |q| ≤ c) (hr : |r| ≤ c)
    (he1 : e1 ≤ c) (he2 : e2 ≤ c) (he3 : e3 ≤ c) (hc : c ≤ 1 / 8) :
    |(X * Y * Z) ^ 2 - 1 - 2 * (p + q + r)| ≤ 4 * (e1 + e2 + e3) + 61 * c ^ 2 := by
  have hc0 : 0 ≤ c := le_trans (abs_nonneg _) hp
  set P := X - 1 with hP
  set Q' := Y - 1 with hQ
  set R := Z - 1 with hR
  have hPa : |P| ≤ 2 * c := by
    calc |P| = |(P - p) + p| := by ring_nf
      _ ≤ |P - p| + |p| := abs_add_le _ _
      _ ≤ 2 * c := by rw [hP]; linarith [show |X - 1 - p| = |P - p| by rw [hP]]
  have hQa : |Q'| ≤ 2 * c := by
    calc |Q'| = |(Q' - q) + q| := by ring_nf
      _ ≤ |Q' - q| + |q| := abs_add_le _ _
      _ ≤ 2 * c := by rw [hQ]; linarith [show |Y - 1 - q| = |Q' - q| by rw [hQ]]
  have hRa : |R| ≤ 2 * c := by
    calc |R| = |(R - r) + r| := by ring_nf
      _ ≤ |R - r| + |r| := abs_add_le _ _
      _ ≤ 2 * c := by rw [hR]; linarith [show |Z - 1 - r| = |R - r| by rw [hR]]
  have hX : X = 1 + P := by rw [hP]; ring
  have hY : Y = 1 + Q' := by rw [hQ]; ring
  have hZ : Z = 1 + R := by rw [hR]; ring
  set σ := p + q + r with hσ
  set E := e1 + e2 + e3 with hE
  -- T - 1 - σ
  have hprod : X * Y * Z - 1 - σ = (P - p) + (Q' - q) + (R - r) + (P * Q' + Q' * R + P * R + P * Q' * R) := by
    rw [hX, hY, hZ, hσ]; ring
  have hPQ : |P * Q'| ≤ 4 * c ^ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg P, abs_nonneg Q']
  have hQR : |Q' * R| ≤ 4 * c ^ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg R, abs_nonneg Q']
  have hPR : |P * R| ≤ 4 * c ^ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg P, abs_nonneg R]
  have hPQR : |P * Q' * R| ≤ c ^ 2 := by
    rw [abs_mul]
    have : |P * Q'| * |R| ≤ 4 * c ^ 2 * (2 * c) := mul_le_mul hPQ hRa (abs_nonneg _) (by positivity)
    nlinarith
  have hT : |X * Y * Z - 1 - σ| ≤ E + 13 * c ^ 2 := by
    rw [hprod]
    have a1 : |P - p| ≤ e1 := by rw [hP]; exact h1
    have a2 : |Q' - q| ≤ e2 := by rw [hQ]; exact h2
    have a3 : |R - r| ≤ e3 := by rw [hR]; exact h3
    calc |(P - p) + (Q' - q) + (R - r) + (P * Q' + Q' * R + P * R + P * Q' * R)|
        ≤ |P - p| + |Q' - q| + |R - r| + (|P * Q'| + |Q' * R| + |P * R| + |P * Q' * R|) := by
          have := abs_add_le ((P - p) + (Q' - q) + (R - r)) (P * Q' + Q' * R + P * R + P * Q' * R)
          have := abs_add_le ((P - p) + (Q' - q)) (R - r)
          have := abs_add_le (P - p) (Q' - q)
          have := abs_add_le (P * Q' + Q' * R + P * R) (P * Q' * R)
          have := abs_add_le (P * Q' + Q' * R) (P * R)
          have := abs_add_le (P * Q') (Q' * R)
          linarith
      _ ≤ E + 13 * c ^ 2 := by rw [hE]; linarith
  have hσa : |σ| ≤ 3 * c := by
    rw [hσ]
    have := abs_add_le (p + q) r
    have := abs_add_le p q
    linarith
  set T := X * Y * Z with hTdef
  have hsq : T ^ 2 - 1 - 2 * σ = (T - 1 - σ) * (T + 1 + σ) + σ ^ 2 := by ring
  have hTp : |T + 1 + σ| ≤ 4 := by
    have : T + 1 + σ = (T - 1 - σ) + 2 + 2 * σ := by ring
    rw [this]
    have := abs_add_le ((T - 1 - σ) + 2) (2 * σ)
    have := abs_add_le (T - 1 - σ) 2
    have h2s : |2 * σ| = 2 * |σ| := by rw [abs_mul]; norm_num
    have : |(2 : ℝ)| = 2 := by norm_num
    have hE3 : E ≤ 3 * c := by rw [hE]; linarith
    nlinarith
  rw [hsq]
  calc |(T - 1 - σ) * (T + 1 + σ) + σ ^ 2|
      ≤ |(T - 1 - σ) * (T + 1 + σ)| + |σ ^ 2| := abs_add_le _ _
    _ = |T - 1 - σ| * |T + 1 + σ| + σ ^ 2 := by rw [abs_mul, abs_pow, sq_abs]
    _ ≤ (E + 13 * c ^ 2) * 4 + (3 * c) ^ 2 := by
        have : σ ^ 2 ≤ (3 * c) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hσa 2
        nlinarith [abs_nonneg (T - 1 - σ), abs_nonneg (T + 1 + σ)]
    _ = 4 * (e1 + e2 + e3) + 61 * c ^ 2 := by rw [hE]; ring

/-- `log (1+v) ∈ [v - v², v]` for `v ≥ 0`. -/
theorem log_one_add_bounds (v : ℝ) (hv : 0 ≤ v) :
    v - v ^ 2 ≤ Real.log (1 + v) ∧ Real.log (1 + v) ≤ v := by
  have hpos : 0 < 1 + v := by linarith
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hpos
    have : v - v ^ 2 ≤ 1 - (1 + v)⁻¹ := by
      rw [show 1 - (1 + v)⁻¹ = v / (1 + v) by field_simp; ring, le_div_iff₀ hpos]
      nlinarith [sq_nonneg v]
    linarith
  · have := Real.log_le_sub_one_of_pos hpos
    linarith

set_option maxHeartbeats 1000000 in
/-- `w^η = 1 + jℓ/m + O(j²ℓ²/m²)`, `w = ((k+1)/(m+1))/(k/m)`, `m = k + j`. -/
theorem wpow_bounds (k j : ℕ) (η : ℝ) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hℓ : 2 ≤ Real.log ((k + j : ℕ) : ℝ))
    (hη : |η - ((k + j : ℕ) : ℝ) * Real.log ((k + j : ℕ) : ℝ)| ≤ 3 * Real.log ((k + j : ℕ) : ℝ))
    (hsmall : 200 * ((j : ℝ) ^ 2 * Real.log ((k + j : ℕ) : ℝ) ^ 2) ≤ ((k + j : ℕ) : ℝ)) :
    |((((k + 1 : ℕ) : ℝ) / ((k + j : ℕ) + 1 : ℝ)) / ((k : ℝ) / ((k + j : ℕ) : ℝ))) ^ η
        - 1 - (j : ℝ) * Real.log ((k + j : ℕ) : ℝ) / ((k + j : ℕ) : ℝ)|
      ≤ 17 * (j : ℝ) ^ 2 * Real.log ((k + j : ℕ) : ℝ) ^ 2 / ((k + j : ℕ) : ℝ) ^ 2 := by
  set M : ℝ := ((k + j : ℕ) : ℝ) with hM
  set ℓ := Real.log M with hℓdef
  set J : ℝ := (j : ℝ) with hJ
  set K : ℝ := (k : ℝ) with hK
  have hMKJ : M = K + J := by rw [hM, hK, hJ]; push_cast; ring
  have hJ1 : (1 : ℝ) ≤ J := by rw [hJ]; exact_mod_cast hj1
  have hJK : J ≤ K := by rw [hJ, hK]; exact_mod_cast hjk
  have hK0 : 0 < K := by linarith
  have hM0 : 0 < M := by linarith
  have hK2 : M / 2 ≤ K := by linarith
  have hk1 : (((k + 1 : ℕ) : ℝ)) = K + 1 := by rw [hK]; push_cast; ring
  rw [hk1]
  set v : ℝ := J / ((M + 1) * K) with hv
  have hw : ((K + 1) / (M + 1)) / (K / M) = 1 + v := by
    rw [hv]; field_simp; rw [hMKJ]; ring
  rw [hw]
  have hv0 : 0 ≤ v := by positivity
  have hηhi : η ≤ M * ℓ + 3 * ℓ := by linarith [(abs_le.mp hη).2]
  have hηlo : M * ℓ - 3 * ℓ ≤ η := by linarith [(abs_le.mp hη).1]
  -- basic facts
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hJ0 : 0 ≤ J := by linarith
  have hJ2 : 1 ≤ J ^ 2 := by nlinarith
  have hJJ : J ≤ J ^ 2 := by nlinarith
  have hℓ2 : 2 * ℓ ≤ ℓ ^ 2 := by nlinarith
  have hℓℓ : ℓ ≤ ℓ ^ 2 := by nlinarith
  have hJℓ : ℓ ^ 2 ≤ J ^ 2 * ℓ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hJ2 (sq_nonneg ℓ); linarith
  have hJ4 : J ^ 2 * 4 ≤ J ^ 2 * ℓ ^ 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hM800 : 800 ≤ M := by linarith
  have hℓM : 3 * ℓ ≤ M := by linarith
  have hMl : 0 ≤ M * ℓ := mul_nonneg hM0.le hℓ0
  have hJl : 0 ≤ J * ℓ := mul_nonneg hJ0 hℓ0
  have hMJl : 0 ≤ M * J * ℓ := mul_nonneg (mul_nonneg hM0.le hJ0) hℓ0
  have h3l : 3 * ℓ ≤ M * ℓ := mul_le_mul_of_nonneg_right (by linarith) hℓ0
  have hη0 : 0 ≤ η := by linarith
  have hKM : M ^ 2 ≤ 2 * (M + 1) * K := by nlinarith
  -- z = η log(1+v)
  set z : ℝ := η * Real.log (1 + v) with hz
  obtain ⟨hl1, hl2⟩ := log_one_add_bounds v hv0
  have hz_hi : z ≤ η * v := by rw [hz]; exact mul_le_mul_of_nonneg_left hl2 hη0
  have hz_lo : η * v - η * v ^ 2 ≤ z := by
    rw [hz]
    have := mul_le_mul_of_nonneg_left hl1 hη0
    have e : η * (v - v ^ 2) = η * v - η * v ^ 2 := by ring
    linarith
  -- |η v - Jℓ/M| ≤ 12 J²ℓ/M²
  have hev : |η * v - J * ℓ / M| ≤ 12 * J ^ 2 * ℓ / M ^ 2 := by
    have e : η * v - J * ℓ / M = J * ((η - M * ℓ) * M - M * ℓ + M * J * ℓ + J * ℓ) / (M * (M + 1) * K) := by
      rw [hv, hMKJ]; field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < M * (M + 1) * K),
      abs_of_pos (by linarith : (0:ℝ) < J)]
    have hu : |(η - M * ℓ) * M - M * ℓ + M * J * ℓ + J * ℓ| ≤ 6 * M * J * ℓ := by
      have h1 : |(η - M * ℓ) * M| ≤ 3 * ℓ * M := by
        rw [abs_mul, abs_of_pos hM0]; exact mul_le_mul_of_nonneg_right hη hM0.le
      have h2 := abs_add_le ((η - M * ℓ) * M) (-(M * ℓ) + M * J * ℓ + J * ℓ)
      have h3 : |-(M * ℓ) + M * J * ℓ + J * ℓ| ≤ M * ℓ + M * J * ℓ + J * ℓ := by
        rw [abs_le]; constructor <;> linarith
      have e1 : M * ℓ ≤ M * J * ℓ := by
        have := mul_le_mul_of_nonneg_left hJ1 hMl
        linarith [show M * ℓ * J = M * J * ℓ by ring]
      have e2 : J * ℓ ≤ M * J * ℓ := by
        have := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ M by linarith) hJl
        linarith [show J * ℓ * M = M * J * ℓ by ring]
      have e3 : 3 * ℓ * M = 3 * (M * ℓ) := by ring
      have : (η - M * ℓ) * M - M * ℓ + M * J * ℓ + J * ℓ
          = (η - M * ℓ) * M + (-(M * ℓ) + M * J * ℓ + J * ℓ) := by ring
      rw [this]
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc J * |(η - M * ℓ) * M - M * ℓ + M * J * ℓ + J * ℓ| * M ^ 2
        ≤ J * (6 * M * J * ℓ) * M ^ 2 := by gcongr
      _ = 6 * J ^ 2 * ℓ * M * M ^ 2 := by ring
      _ ≤ 6 * J ^ 2 * ℓ * M * (2 * (M + 1) * K) :=
          mul_le_mul_of_nonneg_left hKM (by positivity)
      _ = 12 * J ^ 2 * ℓ * (M * (M + 1) * K) := by ring
  have hηv2 : η * v ^ 2 ≤ J ^ 2 * ℓ / M ^ 2 := by
    have hv' : v ≤ 2 * J / M ^ 2 := by
      rw [hv, div_le_div_iff₀ (by positivity) (by positivity)]
      calc J * M ^ 2 ≤ J * (2 * (M + 1) * K) := mul_le_mul_of_nonneg_left hKM hJ0
        _ = 2 * J * ((M + 1) * K) := by ring
    have hv2 : v ^ 2 ≤ 4 * J ^ 2 / M ^ 4 := by
      calc v ^ 2 ≤ (2 * J / M ^ 2) ^ 2 := pow_le_pow_left₀ hv0 hv' 2
        _ = 4 * J ^ 2 / M ^ 4 := by field_simp; ring
    calc η * v ^ 2 ≤ (M * ℓ + 3 * ℓ) * (4 * J ^ 2 / M ^ 4) :=
          mul_le_mul hηhi hv2 (by positivity) (by linarith)
      _ ≤ (2 * M * ℓ) * (4 * J ^ 2 / M ^ 4) := by
          apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 8 * J ^ 2 * ℓ / M ^ 3 := by field_simp; ring
      _ ≤ J ^ 2 * ℓ / M ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h0 : 0 ≤ J ^ 2 * ℓ * M ^ 2 := by positivity
          calc 8 * J ^ 2 * ℓ * M ^ 2 = J ^ 2 * ℓ * M ^ 2 * 8 := by ring
            _ ≤ J ^ 2 * ℓ * M ^ 2 * M := mul_le_mul_of_nonneg_left (by linarith) h0
            _ = J ^ 2 * ℓ * M ^ 3 := by ring
  have hzJ : |z - J * ℓ / M| ≤ 13 * J ^ 2 * ℓ / M ^ 2 := by
    rw [abs_le]; obtain ⟨a1, a2⟩ := abs_le.mp hev
    have : J ^ 2 * ℓ / M ^ 2 + 12 * J ^ 2 * ℓ / M ^ 2 = 13 * J ^ 2 * ℓ / M ^ 2 := by ring
    constructor <;> linarith
  -- smallness
  have hJl1 : 1 ≤ J * ℓ := by nlinarith
  have hc : J * ℓ / M ≤ 1 / 200 := by
    rw [div_le_iff₀ hM0]
    have h : J * ℓ ≤ (J * ℓ) ^ 2 := by nlinarith
    rw [mul_pow] at h
    linarith
  have h13 : 13 * J ^ 2 * ℓ / M ^ 2 ≤ J * ℓ / M := by
    rw [div_le_div_iff₀ (by positivity) hM0]
    have h13J : 13 * J ≤ M := by linarith
    have h0 : 0 ≤ J * ℓ * M := by positivity
    calc 13 * J ^ 2 * ℓ * M = J * ℓ * M * (13 * J) := by ring
      _ ≤ J * ℓ * M * M := mul_le_mul_of_nonneg_left h13J h0
      _ = J * ℓ * M ^ 2 := by ring
  have hzabs : |z| ≤ 2 * (J * ℓ / M) := by
    have := abs_add_le (z - J * ℓ / M) (J * ℓ / M)
    rw [show z - J * ℓ / M + J * ℓ / M = z by ring,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ J * ℓ / M)] at this
    linarith
  have hexp := Real.abs_exp_sub_one_sub_id_le (show |z| ≤ 1 by linarith)
  have hpow : (1 + v) ^ η = Real.exp z := by
    rw [Real.rpow_def_of_pos (by linarith), hz, mul_comm]
  rw [hpow]
  have hz2 : z ^ 2 ≤ 4 * J ^ 2 * ℓ ^ 2 / M ^ 2 := by
    have : z ^ 2 ≤ (2 * (J * ℓ / M)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hzabs 2
    calc z ^ 2 ≤ (2 * (J * ℓ / M)) ^ 2 := this
      _ = 4 * J ^ 2 * ℓ ^ 2 / M ^ 2 := by field_simp; ring
  have h13' : 13 * J ^ 2 * ℓ / M ^ 2 ≤ 13 * J ^ 2 * ℓ ^ 2 / M ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hℓℓ (by positivity)
  calc |Real.exp z - 1 - J * ℓ / M|
      = |(Real.exp z - 1 - z) + (z - J * ℓ / M)| := by ring_nf
    _ ≤ |Real.exp z - 1 - z| + |z - J * ℓ / M| := abs_add_le _ _
    _ ≤ 4 * J ^ 2 * ℓ ^ 2 / M ^ 2 + 13 * J ^ 2 * ℓ ^ 2 / M ^ 2 := by linarith
    _ = 17 * J ^ 2 * ℓ ^ 2 / M ^ 2 := by ring

end N00001
