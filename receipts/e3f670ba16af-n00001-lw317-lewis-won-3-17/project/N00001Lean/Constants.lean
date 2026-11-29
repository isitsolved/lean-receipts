import N00001Lean.Tail

/-!
# The constants `Z = ∑ π_j`, `μ = (∑ j π_j)/Z`, and a summable majorant
-/

open Real Finset Filter Topology

namespace N00001

/-- `μ` exactly as in the statement of IIS-N-00001. -/
noncomputable def μ : ℝ :=
  (∑' j : ℕ, (j : ℝ) / (4 ^ j * (j.factorial : ℝ) ^ 2)) /
    (∑' j : ℕ, 1 / (4 ^ j * (j.factorial : ℝ) ^ 2))

noncomputable def Z : ℝ := ∑' j : ℕ, piw j

theorem piw_le_geom (j : ℕ) : piw j ≤ (1 / 4) ^ j := by
  unfold piw
  have h1 : (1 : ℝ) ≤ (j.factorial : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j)
    nlinarith
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (show (0:ℝ) < 4 by norm_num) j]

theorem summable_piw : Summable piw :=
  Summable.of_nonneg_of_le (fun j => (piw_pos j).le) piw_le_geom
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem summable_jpiw : Summable (fun j : ℕ => (j : ℝ) * piw j) := by
  have hg : Summable (fun j : ℕ => (j : ℝ) ^ 1 * (1 / 4 : ℝ) ^ j) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num)
  refine Summable.of_nonneg_of_le (fun j => by have := piw_pos j; positivity) (fun j => ?_) hg
  rw [pow_one]
  exact mul_le_mul_of_nonneg_left (piw_le_geom j) (Nat.cast_nonneg _)

theorem Z_ge_one : 1 ≤ Z := by
  have h := summable_piw.le_tsum 0 (fun j _ => (piw_pos j).le)
  unfold piw at h
  simpa [Z, piw] using h

theorem Z_pos : 0 < Z := lt_of_lt_of_le one_pos Z_ge_one

theorem jpiw_tsum_le : ∑' j : ℕ, (j : ℝ) * piw j ≤ 4 / 9 := by
  have hg : Summable (fun j : ℕ => (j : ℝ) * (1 / 4 : ℝ) ^ j) := by
    have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 1 / 4) (by norm_num)
    simpa using this
  have hle : ∑' j : ℕ, (j : ℝ) * piw j ≤ ∑' j : ℕ, (j : ℝ) * (1 / 4 : ℝ) ^ j :=
    Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (piw_le_geom j) (Nat.cast_nonneg _))
      summable_jpiw hg
  have hval : ∑' j : ℕ, (j : ℝ) * (1 / 4 : ℝ) ^ j = 4 / 9 := by
    rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num)]; norm_num
  linarith

theorem μ_eq : μ = (∑' j : ℕ, (j : ℝ) * piw j) / Z := by
  unfold μ Z piw
  congr 1
  congr 1; ext j; ring

theorem μ_nonneg : 0 ≤ μ := by
  rw [μ_eq]
  apply div_nonneg _ Z_pos.le
  exact tsum_nonneg (fun j => by have := piw_pos j; positivity)

theorem μ_le : μ ≤ 4 / 9 := by
  rw [μ_eq, div_le_iff₀ Z_pos]
  have := jpiw_tsum_le
  nlinarith [Z_ge_one]

theorem hasSum_centered : HasSum (fun j : ℕ => ((j : ℝ) - μ) * piw j) 0 := by
  have h1 := summable_jpiw.hasSum
  have h2 := (summable_piw.hasSum).mul_left μ
  have h3 := h1.sub h2
  have e : ∑' j : ℕ, (j : ℝ) * piw j - μ * Z = 0 := by
    rw [μ_eq]; field_simp [Z_pos.ne']; ring
  rw [show Z = ∑' j : ℕ, piw j from rfl] at e
  rw [← e]
  convert h3 using 1
  ext j; ring

/-- A summable majorant: `Bt j = 24 * 192^j / j!`. -/
noncomputable def Bt (j : ℕ) : ℝ := 24 * (192 ^ j / (j.factorial : ℝ))

theorem summable_Bt : Summable Bt := (Real.summable_pow_div_factorial 192).mul_left 24

theorem Bt_nonneg (j : ℕ) : 0 ≤ Bt j := by unfold Bt; positivity

theorem j4B_le (j : ℕ) : (j : ℝ) ^ 4 * B j ≤ Bt j := by
  unfold B Bt
  have hj4 : (j : ℝ) ^ 4 ≤ 24 * 3 ^ j := by
    have h := Real.pow_div_factorial_le_exp (j : ℝ) (Nat.cast_nonneg _) 4
    have he : Real.exp (j : ℝ) ≤ 3 ^ j := by
      rw [show Real.exp (j : ℝ) = Real.exp 1 ^ j by rw [← Real.exp_natCast_mul, mul_one]]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) j
    have : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [this, div_le_iff₀ (by norm_num)] at h
    linarith
  have hf : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hf2 : (j.factorial : ℝ) ≤ (j.factorial : ℝ) ^ 2 := by nlinarith
  have hpos : (0 : ℝ) < j.factorial := by positivity
  calc (j : ℝ) ^ 4 * (64 ^ j / (j.factorial : ℝ) ^ 2)
      ≤ (24 * 3 ^ j) * (64 ^ j / (j.factorial : ℝ)) := by
        apply mul_le_mul hj4 _ (by positivity) (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) hpos hf2
    _ = 24 * (192 ^ j / (j.factorial : ℝ)) := by
        rw [show (192 : ℝ) ^ j = 3 ^ j * 64 ^ j by rw [← mul_pow]; norm_num]; ring

theorem jpB_le (j p : ℕ) (hp : p ≤ 4) : (j : ℝ) ^ p * B j ≤ Bt j := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    simp only [Nat.cast_zero]
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · subst hp0; unfold B Bt; norm_num
    · rw [zero_pow (by omega), zero_mul]; exact Bt_nonneg 0
  · have h1 : (1 : ℝ) ≤ j := by exact_mod_cast h
    have : (j : ℝ) ^ p ≤ (j : ℝ) ^ 4 := pow_le_pow_right₀ h1 hp
    exact le_trans (mul_le_mul_of_nonneg_right this (B_pos j).le) (j4B_le j)

end N00001
