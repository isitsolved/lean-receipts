import N00001Lean.Constants

/-!
# IIS-N-00001: `h(m) - τ_m - μ log m → 3μ`

For a shift `c`, put `d = μ(log m + 3) + c`, `η = h(m) - d - 2m`, `ρ = ((1+1/m)^d)^2` and
`Φ = m (G_{m+1}(η-2) - ρ G_m(η))`. Then `Φ → -2cZ`. The sign of `Φ` is the sign of
`F_{h-d}(m+1) - F_{h-d}(m)`, and the crossing is unique, which pins `τ_m` between
`h - μ(log m+3) - |c|` and `h - μ(log m+3) + |c|` for large `m`.
-/

open Real Finset Filter Topology

namespace N00001

noncomputable def dd (c : ℝ) (m : ℕ) : ℝ := μ * (Real.log m + 3) + c
noncomputable def ee (c : ℝ) (m : ℕ) : ℝ := hfun m - dd c m - 2 * m
noncomputable def rho (c : ℝ) (m : ℕ) : ℝ := ((1 + 1 / (m : ℝ)) ^ (dd c m)) ^ 2
noncomputable def Phi (c : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) * (G (m + 1) (ee c m - 2) - rho c m * G m (ee c m))

def NN (m : ℕ) : ℕ := m / 2 + 1

noncomputable def P1 (c : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range (NN m), ((m : ℝ) * (W (m + 1) j (ee c m - 2) - W m j (ee c m))
    - 2 * j * (Real.log m + 3) * W m j (ee c m))
noncomputable def AA (c : ℝ) (m : ℕ) : ℝ := ∑ j ∈ range (NN m), ((j : ℝ) - μ) * W m j (ee c m)
noncomputable def SS (c : ℝ) (m : ℕ) : ℝ := ∑ j ∈ range (NN m), W m j (ee c m)
noncomputable def δδ (c : ℝ) (m : ℕ) : ℝ := (m : ℝ) * (rho c m - 1) - 2 * dd c m
noncomputable def P3 (c : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) * ∑ j ∈ Ico (NN m) (m + 1), W (m + 1) j (ee c m - 2)
    - (m : ℝ) * rho c m * ∑ j ∈ Ico (NN m) m, W m j (ee c m)

theorem Phi_decomp (c : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    Phi c m = P1 c m + 2 * ((Real.log m + 3) * AA c m) - (δδ c m + 2 * c) * SS c m + P3 c m := by
  have hN1 : NN m ≤ m + 1 := by unfold NN; omega
  have hN0 : NN m ≤ m := by unfold NN; omega
  have key : P1 c m + 2 * ((Real.log m + 3) * AA c m) - (δδ c m + 2 * c) * SS c m
      = ∑ j ∈ range (NN m), ((m : ℝ) * W (m + 1) j (ee c m - 2) - (m : ℝ) * rho c m * W m j (ee c m)) := by
    unfold P1 AA SS
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold δδ dd
    ring
  unfold Phi G
  rw [← Finset.sum_range_add_sum_Ico _ hN1, ← Finset.sum_range_add_sum_Ico _ hN0]
  rw [show P1 c m + 2 * ((Real.log m + 3) * AA c m) - (δδ c m + 2 * c) * SS c m + P3 c m
      = (P1 c m + 2 * ((Real.log m + 3) * AA c m) - (δδ c m + 2 * c) * SS c m) + P3 c m by ring,
    key]
  unfold P3
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-! ### Large `m` -/

def Good (c : ℝ) (m : ℕ) : Prop :=
  2 ≤ m ∧ 3 ≤ Real.log m ∧ 8 * Real.log m ≤ m ∧ |dd c m| ≤ Real.log m

theorem tendsto_log_nat : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_logpow_div (n : ℕ) : Tendsto (fun m : ℕ => Real.log m ^ n / m) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  refine h.congr (fun m => ?_)
  simp

theorem eventually_good (c : ℝ) : ∀ᶠ m : ℕ in atTop, Good c m := by
  have h1 := tendsto_log_nat.eventually_ge_atTop (3 + 2 * |c| + 3)
  have h2 := (tendsto_logpow_div 1).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))
  have h3 := eventually_ge_atTop 2
  filter_upwards [h1, h2, h3] with m hm1 hm2 hm3
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  refine ⟨hm3, by linarith [abs_nonneg c], ?_, ?_⟩
  · simp only [pow_one] at hm2
    rw [div_lt_iff₀ hm0] at hm2; linarith
  · unfold dd
    have hμ0 := μ_nonneg
    have hμ1 := μ_le
    have hl : 0 ≤ Real.log m := by linarith [abs_nonneg c]
    rw [abs_le]; constructor
    · have : 0 ≤ μ * (Real.log m + 3) := by positivity
      linarith [neg_abs_le c]
    · have : μ * (Real.log m + 3) ≤ 4 / 9 * (Real.log m + 3) :=
        mul_le_mul_of_nonneg_right hμ1 (by linarith)
      linarith [le_abs_self c]

theorem good_facts (c : ℝ) (m : ℕ) (hg : Good c m) :
    |ee c m - m * Real.log m| ≤ 3 * Real.log m ∧
    (m : ℝ) * (Real.log m - 2) ≤ ee c m ∧
    3 ≤ Real.log ((m + 1 : ℕ) : ℝ) ∧
    ((m + 1 : ℕ) : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - 2) ≤ ee c m - 2 ∧
    2 * |dd c m| ≤ m := by
  obtain ⟨hm2, hl3, hl8, hd⟩ := hg
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨hE1, hE2⟩ := E_bounds m hm1
  have hee : ee c m = (hfun m - 2 * m) - dd c m := by unfold ee; ring
  obtain ⟨hd1, hd2⟩ := abs_le.mp hd
  set ℓ := Real.log m
  have hcast : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
  have hlog1 : Real.log ((m : ℝ) + 1) ≤ ℓ + 1 / m := by
    have h := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ) + 1) / m by positivity)
    rw [Real.log_div (by linarith) hm0.ne'] at h
    have : ((m : ℝ) + 1) / m - 1 = 1 / m := by field_simp; ring
    linarith
  have hlog1' : ℓ ≤ Real.log ((m : ℝ) + 1) := Real.log_le_log hm0 (by linarith)
  have h1m : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm0]; exact_mod_cast hm1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> nlinarith
  · nlinarith
  · rw [hcast]; linarith
  · rw [hcast]
    have h3 : ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) - 2) ≤ ((m : ℝ) + 1) * (ℓ + 1 / m - 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e : ((m : ℝ) + 1) * (ℓ + 1 / m - 2) = (m : ℝ) * ℓ + ℓ + 1 + 1 / m - 2 * m - 2 := by
      field_simp; ring
    nlinarith
  · linarith

/-! ### The five limits -/

theorem W_nonneg (s j : ℕ) (e : ℝ) : 0 ≤ W s j e := by unfold W; positivity

theorem P1_bound (c : ℝ) (m : ℕ) (hg : Good c m) :
    |P1 c m| ≤ 100000 * (Real.log m ^ 4 / m) * ∑' j, Bt j := by
  obtain ⟨hη, hηlo, -, -, -⟩ := good_facts c m hg
  obtain ⟨hm2, hl3, hl8, -⟩ := hg
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  unfold P1
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ range (NN m), |(m : ℝ) * (W (m + 1) j (ee c m - 2) - W m j (ee c m))
        - 2 * j * (Real.log m + 3) * W m j (ee c m)|
      ≤ ∑ j ∈ range (NN m), 100000 * (Real.log m ^ 4 / m) * Bt j := by
        apply Finset.sum_le_sum
        intro j hj
        have hjN : 2 * j ≤ m := by
          have := Finset.mem_range.mp hj; unfold NN at this; omega
        rcases Nat.eq_zero_or_pos j with h0 | hpos
        · subst h0
          rw [W_zero _ _ (by omega), W_zero _ _ hm1]
          simp only [sub_self, mul_zero, Nat.cast_zero, zero_mul, abs_zero]
          have := Bt_nonneg 0
          positivity
        · have h := W_ratio m j (ee c m) hpos hjN (by linarith) hη hl8
          refine h.trans ?_
          have hb := j4B_le j
          have e : 100000 * ((j : ℝ) ^ 4 * Real.log m ^ 4 / m) * B j
              = 100000 * (Real.log m ^ 4 / m) * ((j : ℝ) ^ 4 * B j) := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 100000 * (Real.log m ^ 4 / m) * ∑ j ∈ range (NN m), Bt j := by rw [Finset.mul_sum]
    _ ≤ 100000 * (Real.log m ^ 4 / m) * ∑' j, Bt j := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact summable_Bt.sum_le_tsum _ (fun j _ => Bt_nonneg j)

theorem tendsto_P1 (c : ℝ) : Tendsto (P1 c) atTop (𝓝 0) := by
  have hb : Tendsto (fun m : ℕ => 100000 * (Real.log m ^ 4 / m) * ∑' j, Bt j) atTop (𝓝 0) := by
    have := ((tendsto_logpow_div 4).const_mul 100000).mul_const (∑' j, Bt j)
    simpa using this
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun m => abs_nonneg _)) ?_ hb
  filter_upwards [eventually_good c] with m hm
  simp only [Function.comp_apply]
  exact P1_bound c m hm

/-- `|W_m(j) - π_j| ≤ 112 (ℓ/m) Bt j` for `2j ≤ m`. -/
theorem W_pi_bound (c : ℝ) (m j : ℕ) (hg : Good c m) (hj : 2 * j ≤ m) :
    |W m j (ee c m) - piw j| ≤ 112 * (Real.log m / m) * Bt j := by
  obtain ⟨hη, -, -, -, -⟩ := good_facts c m hg
  obtain ⟨hm2, hl3, hl8, -⟩ := hg
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    rw [W_zero _ _ (by omega)]
    unfold piw; norm_num
    have := Bt_nonneg 0
    positivity
  · have h := W_near_pi m j (ee c m) hpos hj (by linarith) hη (by linarith)
    refine h.trans ?_
    have hb := jpB_le j 2 (by norm_num)
    have e : 112 * (Real.log m / m) * (j : ℝ) ^ 2 * B j = 112 * (Real.log m / m) * ((j : ℝ) ^ 2 * B j) := by
      ring
    rw [e]
    have : 0 ≤ Real.log m / m := by
      apply div_nonneg _ hm0.le; linarith
    exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem tendsto_NN : Tendsto NN atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr (fun b => ⟨2 * b, fun m hm => by unfold NN; omega⟩)

theorem tendsto_SS (c : ℝ) : Tendsto (SS c) atTop (𝓝 Z) := by
  have hpart : Tendsto (fun m => ∑ j ∈ range (NN m), piw j) atTop (𝓝 Z) :=
    summable_piw.tendsto_sum_tsum_nat.comp tendsto_NN
  have hdiff : Tendsto (fun m => SS c m - ∑ j ∈ range (NN m), piw j) atTop (𝓝 0) := by
    have hb : Tendsto (fun m : ℕ => 112 * (Real.log m ^ 1 / m) * ∑' j, Bt j) atTop (𝓝 0) := by
      have := ((tendsto_logpow_div 1).const_mul 112).mul_const (∑' j, Bt j)
      simpa using this
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun m => abs_nonneg _)) ?_ hb
    filter_upwards [eventually_good c] with m hm
    simp only [Function.comp_apply]
    unfold SS
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ range (NN m), |W m j (ee c m) - piw j|
        ≤ ∑ j ∈ range (NN m), 112 * (Real.log m / m) * Bt j := by
          apply Finset.sum_le_sum; intro j hj
          have hjN : 2 * j ≤ m := by
            have := Finset.mem_range.mp hj; unfold NN at this; omega
          exact W_pi_bound c m j hm hjN
      _ = 112 * (Real.log m / m) * ∑ j ∈ range (NN m), Bt j := by rw [Finset.mul_sum]
      _ ≤ 112 * (Real.log m ^ 1 / m) * ∑' j, Bt j := by
          rw [pow_one]
          obtain ⟨hm2, hl3, -, -⟩ := hm
          have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
          have : 0 ≤ Real.log m / m := div_nonneg (by linarith) hm0.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact summable_Bt.sum_le_tsum _ (fun j _ => Bt_nonneg j)
  have := hdiff.add hpart
  simpa using this

theorem jpiw_le_half (j : ℕ) : (j : ℝ) * piw j ≤ (1 / 2) ^ j := by
  have h1 : (j : ℝ) ≤ 2 ^ j := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h2 := piw_le_geom j
  calc (j : ℝ) * piw j ≤ 2 ^ j * (1 / 4) ^ j :=
        mul_le_mul h1 h2 (piw_pos j).le (by positivity)
    _ = (1 / 2) ^ j := by rw [← mul_pow]; norm_num

/-- `|∑_{j<N} (j-μ) π_j| ≤ 2 (1/2)^N` for `N ≥ 1`. -/
theorem centered_partial (N : ℕ) (hN : 1 ≤ N) :
    |∑ j ∈ range N, ((j : ℝ) - μ) * piw j| ≤ 2 * (1 / 2) ^ N := by
  set f : ℕ → ℝ := fun j => ((j : ℝ) - μ) * piw j with hf
  have hs : Summable f := hasSum_centered.summable
  have hsplit := hs.sum_add_tsum_nat_add N
  rw [hasSum_centered.tsum_eq] at hsplit
  have heq : ∑ j ∈ range N, f j = -∑' i, f (i + N) := by linarith
  rw [heq, abs_neg]
  have hbound : ∀ i, |f (i + N)| ≤ (1 / 2) ^ (i + N) := by
    intro i
    simp only [hf]
    rw [abs_mul, abs_of_pos (piw_pos _)]
    have hμ0 := μ_nonneg
    have hμ1 := μ_le
    have hiN : (1 : ℝ) ≤ ((i + N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i + N by omega)
    have : |((i + N : ℕ) : ℝ) - μ| ≤ ((i + N : ℕ) : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    calc |((i + N : ℕ) : ℝ) - μ| * piw (i + N) ≤ ((i + N : ℕ) : ℝ) * piw (i + N) :=
          mul_le_mul_of_nonneg_right this (piw_pos _).le
      _ ≤ (1 / 2) ^ (i + N) := jpiw_le_half _
  have hgeo : Summable (fun i : ℕ => ((1 : ℝ) / 2) ^ (i + N)) := by
    have := (summable_geometric_two).mul_right (((1 : ℝ) / 2) ^ N)
    refine this.congr (fun i => ?_)
    rw [pow_add]
  have habs : Summable (fun i => ‖f (i + N)‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => by rw [Real.norm_eq_abs]; exact hbound i) hgeo
  calc |∑' i, f (i + N)| = ‖∑' i, f (i + N)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' i, ‖f (i + N)‖ := norm_tsum_le_tsum_norm habs
    _ ≤ ∑' i : ℕ, ((1 : ℝ) / 2) ^ (i + N) :=
        Summable.tsum_le_tsum (fun i => by rw [Real.norm_eq_abs]; exact hbound i) habs hgeo
    _ = 2 * (1 / 2) ^ N := by
        rw [show (fun i : ℕ => ((1 : ℝ) / 2) ^ (i + N)) = fun i => ((1 : ℝ) / 2) ^ i * (1 / 2) ^ N by
          ext i; rw [pow_add]]
        rw [tsum_mul_right, tsum_geometric_two]

theorem tendsto_AA (c : ℝ) : Tendsto (fun m : ℕ => (Real.log m + 3) * AA c m) atTop (𝓝 0) := by
  -- |A| ≤ 224 (ℓ/m) ΣBt + 2(1/2)^N, and 2(1/2)^N ≤ 4/m
  have hb : Tendsto (fun m : ℕ => (224 * (∑' j, Bt j)) * ((Real.log m ^ 2 / m) + 3 * (Real.log m ^ 1 / m))
      + 4 * ((Real.log m ^ 1 / m) + 3 * (Real.log m ^ 0 / m))) atTop (𝓝 0) := by
    have t2 := tendsto_logpow_div 2
    have t1 := tendsto_logpow_div 1
    have t0 := tendsto_logpow_div 0
    have := ((t2.add (t1.const_mul 3)).const_mul (224 * ∑' j, Bt j)).add
      ((t1.add (t0.const_mul 3)).const_mul 4)
    simpa using this
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun m => abs_nonneg _)) ?_ hb
  filter_upwards [eventually_good c] with m hm
  simp only [Function.comp_apply]
  have hm' := hm
  obtain ⟨hm2, hl3, -, -⟩ := hm'
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hl0 : 0 ≤ Real.log m := by linarith
  have hμ0 := μ_nonneg
  have hμ1 := μ_le
  -- split A
  have hsplit : AA c m = ∑ j ∈ range (NN m), ((j : ℝ) - μ) * (W m j (ee c m) - piw j)
      + ∑ j ∈ range (NN m), ((j : ℝ) - μ) * piw j := by
    unfold AA; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
  have hA1 : |∑ j ∈ range (NN m), ((j : ℝ) - μ) * (W m j (ee c m) - piw j)|
      ≤ 224 * (Real.log m / m) * ∑' j, Bt j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ range (NN m), |((j : ℝ) - μ) * (W m j (ee c m) - piw j)|
        ≤ ∑ j ∈ range (NN m), 224 * (Real.log m / m) * Bt j := by
          apply Finset.sum_le_sum; intro j hj
          have hjN : 2 * j ≤ m := by
            have := Finset.mem_range.mp hj; unfold NN at this; omega
          rw [abs_mul]
          have h1 : |(j : ℝ) - μ| ≤ (j : ℝ) + 1 := by
            rw [abs_le]; constructor <;> linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
          rcases Nat.eq_zero_or_pos j with h0 | hpos
          · subst h0
            rw [W_zero _ _ (by omega)]
            unfold piw; norm_num
            have := Bt_nonneg 0
            have : 0 ≤ Real.log m / m := div_nonneg hl0 hm0.le
            positivity
          · have hW := W_near_pi m j (ee c m) hpos hjN (by linarith) (good_facts c m hm).1 (by linarith [hm.2.2.1])
            have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hpos
            have h3 : ((j : ℝ) + 1) * (j : ℝ) ^ 2 * B j ≤ 2 * Bt j := by
              have a := jpB_le j 3 (by norm_num)
              have b := jpB_le j 2 (by norm_num)
              nlinarith
            have hlm : 0 ≤ Real.log m / m := div_nonneg hl0 hm0.le
            calc |(j : ℝ) - μ| * |W m j (ee c m) - piw j|
                ≤ ((j : ℝ) + 1) * (112 * (Real.log m / m) * (j : ℝ) ^ 2 * B j) :=
                  mul_le_mul h1 hW (abs_nonneg _) (by positivity)
              _ = 112 * (Real.log m / m) * (((j : ℝ) + 1) * (j : ℝ) ^ 2 * B j) := by ring
              _ ≤ 112 * (Real.log m / m) * (2 * Bt j) := mul_le_mul_of_nonneg_left h3 (by positivity)
              _ = 224 * (Real.log m / m) * Bt j := by ring
      _ = 224 * (Real.log m / m) * ∑ j ∈ range (NN m), Bt j := by rw [Finset.mul_sum]
      _ ≤ 224 * (Real.log m / m) * ∑' j, Bt j := by
          apply mul_le_mul_of_nonneg_left _ (by have := div_nonneg hl0 hm0.le; positivity)
          exact summable_Bt.sum_le_tsum _ (fun j _ => Bt_nonneg j)
  have hA2 : |∑ j ∈ range (NN m), ((j : ℝ) - μ) * piw j| ≤ 4 / m := by
    refine (centered_partial (NN m) (by unfold NN; omega)).trans ?_
    have hN : (m : ℝ) < 2 * (NN m : ℝ) := by
      have : m < 2 * NN m := by unfold NN; omega
      exact_mod_cast this
    have hpow : ((1 : ℝ) / 2) ^ NN m ≤ 1 / (NN m : ℝ) := by
      have h2 : (NN m : ℝ) ≤ 2 ^ NN m := by exact_mod_cast (Nat.lt_two_pow_self).le
      have hNp : (0 : ℝ) < NN m := by exact_mod_cast (show 0 < NN m by unfold NN; omega)
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hNp]
      linarith
    have hNp : (0 : ℝ) < NN m := by exact_mod_cast (show 0 < NN m by unfold NN; omega)
    have : 2 * (1 / (NN m : ℝ)) ≤ 4 / m := by
      rw [show 2 * (1 / (NN m : ℝ)) = 2 / NN m by ring, div_le_div_iff₀ hNp hm0]
      linarith
    linarith
  rw [hsplit, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ Real.log m + 3)]
  have htri := abs_add_le (∑ j ∈ range (NN m), ((j : ℝ) - μ) * (W m j (ee c m) - piw j))
    (∑ j ∈ range (NN m), ((j : ℝ) - μ) * piw j)
  have hS : 0 ≤ ∑' j, Bt j := tsum_nonneg Bt_nonneg
  calc (Real.log m + 3) * |∑ j ∈ range (NN m), ((j : ℝ) - μ) * (W m j (ee c m) - piw j)
        + ∑ j ∈ range (NN m), ((j : ℝ) - μ) * piw j|
      ≤ (Real.log m + 3) * (224 * (Real.log m / m) * ∑' j, Bt j + 4 / m) :=
        mul_le_mul_of_nonneg_left (htri.trans (add_le_add hA1 hA2)) (by linarith)
    _ = (224 * (∑' j, Bt j)) * ((Real.log m ^ 2 / m) + 3 * (Real.log m ^ 1 / m))
        + 4 * ((Real.log m ^ 1 / m) + 3 * (Real.log m ^ 0 / m)) := by
        field_simp

theorem tendsto_δδ (c : ℝ) : Tendsto (δδ c) atTop (𝓝 0) := by
  have hb : Tendsto (fun m : ℕ => 2 * (Real.log m ^ 1 / m) + 4 * (Real.log m ^ 2 / m)) atTop (𝓝 0) := by
    have := ((tendsto_logpow_div 1).const_mul 2).add ((tendsto_logpow_div 2).const_mul 4)
    simpa using this
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun m => abs_nonneg _)) ?_ hb
  filter_upwards [eventually_good c] with m hm
  simp only [Function.comp_apply]
  obtain ⟨-, -, -, -, hd2⟩ := good_facts c m hm
  obtain ⟨hm2, hl3, -, hd⟩ := hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h := rho_bound m (by omega) (dd c m) hd2
  unfold δδ rho
  refine h.trans ?_
  have hd' : (dd c m) ^ 2 ≤ Real.log m ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [show 2 * (Real.log m ^ 1 / m) + 4 * (Real.log m ^ 2 / m)
      = (2 * Real.log m + 4 * Real.log m ^ 2) / m by ring]
  apply div_le_div_of_nonneg_right _ hm0.le
  linarith

theorem rho_le (c : ℝ) (m : ℕ) (hg : Good c m) : rho c m ≤ 3 := by
  obtain ⟨-, -, -, -, hd2⟩ := good_facts c m hg
  obtain ⟨hm2, -, -, -⟩ := hg
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpos : 0 < 1 + 1 / (m : ℝ) := by positivity
  have hLup : Real.log (1 + 1 / (m : ℝ)) ≤ 1 / m := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have hL0 : 0 ≤ Real.log (1 + 1 / (m : ℝ)) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  unfold rho
  rw [Real.rpow_def_of_pos hpos, ← Real.exp_natCast_mul]
  have hx : (2 : ℕ) * (Real.log (1 + 1 / (m : ℝ)) * dd c m) ≤ 1 := by
    push_cast
    have : Real.log (1 + 1 / (m : ℝ)) * dd c m ≤ Real.log (1 + 1 / (m : ℝ)) * |dd c m| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hL0
    have : Real.log (1 + 1 / (m : ℝ)) * |dd c m| ≤ 1 / m * |dd c m| :=
      mul_le_mul_of_nonneg_right hLup (abs_nonneg _)
    have : 1 / (m : ℝ) * |dd c m| ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm0]; linarith
    linarith
  calc Real.exp ((2 : ℕ) * (Real.log (1 + 1 / (m : ℝ)) * dd c m)) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr hx
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

theorem tendsto_P3 (c : ℝ) : Tendsto (P3 c) atTop (𝓝 0) := by
  have hb : Tendsto (fun m : ℕ => 8 * ((m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
    have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
      (show |(1 / 2 : ℝ)| < 1 by rw [abs_of_pos (by norm_num)]; norm_num)).const_mul 8
    simpa using this
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun m => abs_nonneg _)) ?_ hb
  filter_upwards [eventually_good c] with m hm
  simp only [Function.comp_apply]
  obtain ⟨hη, hηlo, hl31, hη1, hd2⟩ := good_facts c m hm
  have hρ := rho_le c m hm
  obtain ⟨hm2, hl3, -, -⟩ := hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hρ0 : 0 ≤ rho c m := by unfold rho; positivity
  have hT1 : ∑ j ∈ Ico (NN m) (m + 1), W (m + 1) j (ee c m - 2) ≤ ((m : ℝ) + 1) * (1 / 2) ^ (m + 1) := by
    calc ∑ j ∈ Ico (NN m) (m + 1), W (m + 1) j (ee c m - 2)
        ≤ ∑ j ∈ Ico (NN m) (m + 1), ((1 : ℝ) / 2) ^ (m + 1) := by
          apply Finset.sum_le_sum; intro j hj
          obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
          unfold NN at hj1
          exact tail_bound (m + 1) j (ee c m - 2) hj2 (by omega) hl31 hη1
      _ = ((Ico (NN m) (m + 1)).card : ℝ) * (1 / 2) ^ (m + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m : ℝ) + 1) * (1 / 2) ^ (m + 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [Nat.card_Ico]
          have : m + 1 - NN m ≤ m + 1 := Nat.sub_le _ _
          exact_mod_cast this
  have hT0 : ∑ j ∈ Ico (NN m) m, W m j (ee c m) ≤ (m : ℝ) * (1 / 2) ^ m := by
    calc ∑ j ∈ Ico (NN m) m, W m j (ee c m)
        ≤ ∑ j ∈ Ico (NN m) m, ((1 : ℝ) / 2) ^ m := by
          apply Finset.sum_le_sum; intro j hj
          obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
          unfold NN at hj1
          exact tail_bound m j (ee c m) hj2 (by omega) hl3 hηlo
      _ = ((Ico (NN m) m).card : ℝ) * (1 / 2) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (1 / 2) ^ m := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [Nat.card_Ico]
          have : m - NN m ≤ m := Nat.sub_le _ _
          exact_mod_cast this
  have hS1 : 0 ≤ ∑ j ∈ Ico (NN m) (m + 1), W (m + 1) j (ee c m - 2) :=
    Finset.sum_nonneg (fun j _ => W_nonneg _ _ _)
  have hS0 : 0 ≤ ∑ j ∈ Ico (NN m) m, W m j (ee c m) :=
    Finset.sum_nonneg (fun j _ => W_nonneg _ _ _)
  unfold P3
  have hhalf : ((m : ℝ) + 1) * (1 / 2) ^ (m + 1) ≤ (m : ℝ) * (1 / 2) ^ m := by
    rw [pow_succ]
    have : 0 ≤ ((1 : ℝ) / 2) ^ m := by positivity
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith
  have hm2' : (m : ℝ) * (1 / 2) ^ m ≤ (m : ℝ) ^ 2 * (1 / 2) ^ m := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
  rw [abs_le]; constructor
  · have : (m : ℝ) * rho c m * ∑ j ∈ Ico (NN m) m, W m j (ee c m) ≤ (m : ℝ) * 3 * ((m : ℝ) * (1 / 2) ^ m) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hρ hm0.le) hT0 hS0 (by positivity)
    have : 0 ≤ (m : ℝ) * ∑ j ∈ Ico (NN m) (m + 1), W (m + 1) j (ee c m - 2) := by positivity
    nlinarith
  · have : (m : ℝ) * ∑ j ∈ Ico (NN m) (m + 1), W (m + 1) j (ee c m - 2) ≤ (m : ℝ) * ((m : ℝ) * (1 / 2) ^ m) :=
      mul_le_mul_of_nonneg_left (hT1.trans hhalf) hm0.le
    have : 0 ≤ (m : ℝ) * rho c m * ∑ j ∈ Ico (NN m) m, W m j (ee c m) := by positivity
    nlinarith

theorem tendsto_Phi (c : ℝ) : Tendsto (Phi c) atTop (𝓝 (-2 * c * Z)) := by
  have h := (((tendsto_P1 c).add ((tendsto_AA c).const_mul 2)).sub
    (((tendsto_δδ c).add (tendsto_const_nhds (x := 2 * c))).mul (tendsto_SS c))).add (tendsto_P3 c)
  have e : (0 : ℝ) + 2 * 0 - (0 + 2 * c) * Z + 0 = -2 * c * Z := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  exact (Phi_decomp c m hm).symm

/-! ### Sign link and the main theorem -/

theorem sign_link (c : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ K : ℝ, 0 < K ∧ F (hfun m - dd c m) (m + 1) - F (hfun m - dd c m) m = K * Phi c m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hb : 0 < 1 + 1 / (m : ℝ) := by positivity
  have hbd : 0 < (1 + 1 / (m : ℝ)) ^ (dd c m) := Real.rpow_pos_of_pos hb _
  have hρ : 0 < rho c m := by unfold rho; positivity
  have hdiag : 0 < ((m.factorial : ℝ) * (m : ℝ) ^ (hfun m - dd c m - 2 * m)) ^ 2 := by
    have := Real.rpow_pos_of_pos hm0 (hfun m - dd c m - 2 * m)
    positivity
  refine ⟨((m.factorial : ℝ) * (m : ℝ) ^ (hfun m - dd c m - 2 * m)) ^ 2 / (rho c m * m),
    by positivity, ?_⟩
  rw [diff_eq_G m hm (dd c m)]
  have hneg : ((1 + 1 / (m : ℝ)) ^ (-dd c m)) ^ 2 = 1 / rho c m := by
    unfold rho
    rw [Real.rpow_neg hb.le, inv_pow]
    exact (one_div _).symm
  rw [hneg]
  unfold Phi ee
  field_simp

theorem conjecture_N00001 (τ : ℕ → ℝ) (hτ : ∀ m, 2 ≤ m → F (τ m) (m + 1) = F (τ m) m) :
    Tendsto (fun m : ℕ => hfun m - τ m - μ * Real.log m) atTop (𝓝 (3 * μ)) := by
  have hZ := Z_pos
  -- τ m is the unique crossing
  have hcross : ∀ m, 2 ≤ m → ∀ t,
      (F t (m + 1) < F t m → t < τ m) ∧ (F t m < F t (m + 1) → τ m < t) := by
    intro m hm t
    obtain ⟨τ0, h0, hlt, hgt, huniq⟩ := crossing_unique m hm
    have hτ0 : τ m = τ0 := huniq _ (hτ m hm)
    rw [hτ0]
    constructor
    · intro h
      by_contra hc
      rcases (not_lt.mp hc).lt_or_eq with h' | h'
      · linarith [hgt t h']
      · rw [← h'] at h; linarith
    · intro h
      by_contra hc
      rcases (not_lt.mp hc).lt_or_eq with h' | h'
      · linarith [hlt t h']
      · rw [h'] at h; linarith
  rw [tendsto_order]
  constructor
  · intro a ha
    -- c < 0: Φ → -2cZ > 0
    set c := -((3 * μ - a) / 2) with hc
    have hc0 : c < 0 := by rw [hc]; linarith
    have hlim := tendsto_Phi c
    have hpos : 0 < -2 * c * Z := by nlinarith
    filter_upwards [hlim.eventually (lt_mem_nhds hpos), eventually_ge_atTop 2] with m hm hm2
    obtain ⟨K, hK, hD⟩ := sign_link c m (by omega)
    have hDp : F (hfun m - dd c m) m < F (hfun m - dd c m) (m + 1) := by
      have : 0 < K * Phi c m := mul_pos hK hm
      linarith
    have := (hcross m hm2 _).2 hDp
    unfold dd at this
    rw [hc] at this
    linarith
  · intro b hb
    set c := (b - 3 * μ) / 2 with hc
    have hc0 : 0 < c := by rw [hc]; linarith
    have hlim := tendsto_Phi c
    have hneg : -2 * c * Z < 0 := by nlinarith
    filter_upwards [hlim.eventually (gt_mem_nhds hneg), eventually_ge_atTop 2] with m hm hm2
    obtain ⟨K, hK, hD⟩ := sign_link c m (by omega)
    have hDn : F (hfun m - dd c m) (m + 1) < F (hfun m - dd c m) m := by
      have : K * Phi c m < 0 := mul_neg_of_pos_of_neg hK hm
      linarith
    have := (hcross m hm2 _).1 hDn
    unfold dd at this
    rw [hc] at this
    linarith

end N00001
