import Mathlib

/-!
# IIS-N-00001, Step 0: the crossover is unique for every `m ≥ 2`

`F t s = ∑_{k=1}^{s} (k! S(s,k) k^(t-2s))^2` (Lewis–Won, arXiv:2609.03081, (3.1), with `n = t`).
For every `m ≥ 2` there is exactly one real `τ` with `F τ (m+1) = F τ m`; below it the smaller
block scores strictly higher and above it the larger block does.
-/

open Real Finset Filter Topology

namespace N00001

/-- The score `F_t(s)` of IIS-N-00001. -/
noncomputable def F (t : ℝ) (s : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 s,
    ((k.factorial : ℝ) * (Nat.stirlingSecond s k : ℝ) * (k : ℝ) ^ (t - 2 * (s : ℝ))) ^ 2

/-! ### Stirling-number facts -/

theorem stirling_pos : ∀ n k : ℕ, 1 ≤ k → k ≤ n → 0 < Nat.stirlingSecond n k
  | 0, k, h1, h2 => by omega
  | n + 1, 0, h1, _ => by omega
  | n + 1, j + 1, _, h2 => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [Nat.stirlingSecond_one_right]
    · rw [Nat.stirlingSecond_succ_succ]
      exact lt_of_lt_of_le (stirling_pos n j hj (by omega)) (Nat.le_add_left _ _)

theorem stirling_one (s : ℕ) (hs : 1 ≤ s) : Nat.stirlingSecond s 1 = 1 := by
  cases s with
  | zero => omega
  | succ r => exact Nat.stirlingSecond_one_right r

/-- Lewis–Won (proof of Prop. 3.16): `S(n+1,k) ≤ C(k+1,2) S(n,k)` for `1 ≤ k ≤ n`. -/
theorem lw_ineq : ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    2 * Nat.stirlingSecond (n + 1) k ≤ k * (k + 1) * Nat.stirlingSecond n k
  | 0, k, h1, h2 => by omega
  | n + 1, 0, h1, _ => by omega
  | n + 1, j + 1, _, h2 => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [Nat.stirlingSecond_one_right]
    · have e1 : Nat.stirlingSecond (n + 1 + 1) (j + 1) =
          (j + 1) * Nat.stirlingSecond (n + 1) (j + 1) + Nat.stirlingSecond (n + 1) j :=
        Nat.stirlingSecond_succ_succ _ _
      have e2 : Nat.stirlingSecond (n + 1) (j + 1) =
          (j + 1) * Nat.stirlingSecond n (j + 1) + Nat.stirlingSecond n j :=
        Nat.stirlingSecond_succ_succ _ _
      have ih2 := lw_ineq n j hj (by omega)
      rcases Nat.lt_or_ge j n with hjn | hjn
      · have ih1 := lw_ineq n (j + 1) (by omega) (by omega)
        have hb : j * (j + 1) * Nat.stirlingSecond n j ≤
            (j + 1) * (j + 1 + 1) * Nat.stirlingSecond n j :=
          Nat.mul_le_mul_right _ (by nlinarith)
        rw [e1]
        calc 2 * ((j + 1) * Nat.stirlingSecond (n + 1) (j + 1) + Nat.stirlingSecond (n + 1) j)
            = (j + 1) * (2 * Nat.stirlingSecond (n + 1) (j + 1))
              + 2 * Nat.stirlingSecond (n + 1) j := by ring
          _ ≤ (j + 1) * ((j + 1) * (j + 1 + 1) * Nat.stirlingSecond n (j + 1))
              + j * (j + 1) * Nat.stirlingSecond n j :=
            Nat.add_le_add (Nat.mul_le_mul_left _ ih1) ih2
          _ ≤ (j + 1) * (j + 1 + 1) *
              ((j + 1) * Nat.stirlingSecond n (j + 1) + Nat.stirlingSecond n j) := by
            nlinarith [hb]
          _ = (j + 1) * (j + 1 + 1) * Nat.stirlingSecond (n + 1) (j + 1) := by rw [e2]
      · have hjn' : j = n := by omega
        subst hjn'
        have hs : Nat.stirlingSecond j (j + 1) = 0 :=
          Nat.stirlingSecond_eq_zero_of_lt (by omega)
        rw [Nat.stirlingSecond_self] at ih2
        rw [e1, e2, hs, Nat.stirlingSecond_self]
        nlinarith [ih2]

/-! ### Rewriting `F` -/

/-- `β s k = k! S(s,k) / k^(2s)`. -/
noncomputable def β (s k : ℕ) : ℝ :=
  (k.factorial : ℝ) * (Nat.stirlingSecond s k : ℝ) / (k : ℝ) ^ (2 * s)

theorem term_eq (s k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    ((k.factorial : ℝ) * (Nat.stirlingSecond s k : ℝ) * (k : ℝ) ^ (t - 2 * (s : ℝ))) ^ 2 =
      β s k ^ 2 * ((k : ℝ) ^ t) ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2s : (2 * (s : ℝ)) = ((2 * s : ℕ) : ℝ) := by push_cast; ring
  rw [Real.rpow_sub hk0, h2s, Real.rpow_natCast]
  unfold β
  have : (k : ℝ) ^ (2 * s) ≠ 0 := by positivity
  field_simp

theorem F_eq (t : ℝ) (s : ℕ) : F t s = ∑ k ∈ Icc 1 s, β s k ^ 2 * ((k : ℝ) ^ t) ^ 2 := by
  unfold F
  refine Finset.sum_congr rfl (fun k hk => ?_)
  exact term_eq s k (Finset.mem_Icc.mp hk).1 t

theorem β_top (m : ℕ) : β m (m + 1) = 0 := by
  unfold β
  rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : m < m + 1)]
  simp

theorem F_eq' (t : ℝ) (m : ℕ) :
    F t m = ∑ k ∈ Icc 1 (m + 1), β m k ^ 2 * ((k : ℝ) ^ t) ^ 2 := by
  rw [F_eq, Finset.sum_Icc_succ_top (by omega), β_top]
  simp

/-- The coefficient of `(k^t)^2` in `F t (m+1) - F t m`. -/
noncomputable def A (m k : ℕ) : ℝ := β (m + 1) k ^ 2 - β m k ^ 2

theorem diff_eq (t : ℝ) (m : ℕ) :
    F t (m + 1) - F t m = ∑ k ∈ Icc 1 (m + 1), A m k * ((k : ℝ) ^ t) ^ 2 := by
  rw [F_eq t (m + 1), F_eq' t m, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold A
  ring

/-! ### Signs of the coefficients -/

theorem A_one (m : ℕ) (hm : 1 ≤ m) : A m 1 = 0 := by
  unfold A β
  rw [stirling_one m hm, stirling_one (m + 1) (by omega)]
  simp

theorem β_nonneg (s k : ℕ) : 0 ≤ β s k := by
  unfold β
  positivity

theorem A_neg (m k : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m) : A m k < 0 := by
  have hp := stirling_pos m k (by omega) hkm
  have hlw := lw_ineq m k (by omega) hkm
  have hnat : Nat.stirlingSecond (m + 1) k < k ^ 2 * Nat.stirlingSecond m k := by
    have : k * (k + 1) < 2 * k ^ 2 := by nlinarith
    nlinarith
  have hreal : (Nat.stirlingSecond (m + 1) k : ℝ) < (k : ℝ) ^ 2 * Nat.stirlingSecond m k := by
    exact_mod_cast hnat
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hpow : (0 : ℝ) < (k : ℝ) ^ (2 * (m + 1)) := by positivity
  have hβm : β m k = (k.factorial : ℝ) * ((k : ℝ) ^ 2 * Nat.stirlingSecond m k) /
      (k : ℝ) ^ (2 * (m + 1)) := by
    unfold β
    have : (k : ℝ) ^ (2 * m) ≠ 0 := by positivity
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
    field_simp
  have hlt : β (m + 1) k < β m k := by
    rw [hβm]
    unfold β
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hreal hf) hpow
  have h0 := β_nonneg (m + 1) k
  unfold A
  nlinarith

theorem A_top_pos (m : ℕ) : 0 < A m (m + 1) := by
  unfold A
  rw [β_top]
  have : 0 < β (m + 1) (m + 1) := by
    unfold β
    rw [Nat.stirlingSecond_self]
    have : (0 : ℝ) < (m + 1).factorial := by exact_mod_cast Nat.factorial_pos _
    positivity
  nlinarith

theorem A_nonpos (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m) : A m k ≤ 0 := by
  rcases Nat.lt_or_ge k 2 with h | h
  · have : k = 1 := by omega
    subst this
    rw [A_one m hm]
  · exact (A_neg m k h hkm).le

/-! ### The normalised difference `g` -/

/-- `g t = (F t (m+1) - F t m) / ((m+1)^t)^2`. -/
noncomputable def g (m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 (m + 1), A m k * (((k : ℝ) / (m + 1)) ^ t) ^ 2

theorem diff_eq_g (m : ℕ) (t : ℝ) :
    F t (m + 1) - F t m = (((m : ℝ) + 1) ^ t) ^ 2 * g m t := by
  rw [diff_eq, g, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Real.div_rpow (by positivity) hm0.le]
  have : ((m : ℝ) + 1) ^ t ≠ 0 := (Real.rpow_pos_of_pos hm0 t).ne'
  field_simp

theorem base_pos (m k : ℕ) (hk : 1 ≤ k) : 0 < (k : ℝ) / (m + 1) := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

theorem base_lt_one (m k : ℕ) (hkm : k ≤ m) : (k : ℝ) / (m + 1) < 1 := by
  rw [div_lt_one (by positivity)]
  have : (k : ℝ) ≤ m := by exact_mod_cast hkm
  linarith

theorem g_strictMono (m : ℕ) (hm : 2 ≤ m) : StrictMono (g m) := by
  intro t t' htt'
  unfold g
  apply Finset.sum_lt_sum
  · intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    rcases Nat.lt_or_ge k (m + 1) with hlt | hge
    · have hkm : k ≤ m := by omega
      have ha := base_pos m k hk1
      have hb := base_lt_one m k hkm
      have h1 := Real.rpow_lt_rpow_of_exponent_gt ha hb htt'
      have h2 : 0 < ((k : ℝ) / (m + 1)) ^ t' := Real.rpow_pos_of_pos ha t'
      have hsq : (((k : ℝ) / (m + 1)) ^ t') ^ 2 ≤ (((k : ℝ) / (m + 1)) ^ t) ^ 2 := by
        nlinarith
      exact mul_le_mul_of_nonpos_left hsq (A_nonpos m k (by omega) hk1 hkm)
    · have : k = m + 1 := by omega
      subst this
      have : ((((m + 1 : ℕ) : ℝ)) / (m + 1)) = 1 := by
        push_cast
        exact div_self (by positivity)
      rw [this, Real.one_rpow, Real.one_rpow]
  · refine ⟨2, Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩, ?_⟩
    have ha := base_pos m 2 (by norm_num)
    have hb := base_lt_one m 2 hm
    have h1 := Real.rpow_lt_rpow_of_exponent_gt ha hb htt'
    have h2 : 0 < ((2 : ℕ) / ((m : ℝ) + 1)) ^ t' := Real.rpow_pos_of_pos ha t'
    have hsq : (((2 : ℕ) / ((m : ℝ) + 1)) ^ t') ^ 2 < (((2 : ℕ) / ((m : ℝ) + 1)) ^ t) ^ 2 := by
      nlinarith
    exact mul_lt_mul_of_neg_left hsq (A_neg m 2 (le_refl _) hm)

theorem g_continuous (m : ℕ) : Continuous (g m) := by
  unfold g
  refine continuous_finsetSum _ (fun k hk => ?_)
  have hk1 := (Finset.mem_Icc.mp hk).1
  have ha := base_pos m k hk1
  exact continuous_const.mul ((Real.continuous_const_rpow ha.ne').pow 2)

/-- `g = (sum over k ≤ m) + A m (m+1)`. -/
theorem g_split (m : ℕ) (t : ℝ) :
    g m t = (∑ k ∈ Icc 1 m, A m k * (((k : ℝ) / (m + 1)) ^ t) ^ 2) + A m (m + 1) := by
  unfold g
  rw [Finset.sum_Icc_succ_top (by omega)]
  congr 1
  have : ((((m + 1 : ℕ) : ℝ)) / (m + 1)) = 1 := by
    push_cast
    exact div_self (by positivity)
  rw [this, Real.one_rpow]
  ring

theorem g_eventually_pos (m : ℕ) : ∃ t, 0 < g m t := by
  have hlim : Tendsto (fun t : ℝ => ∑ k ∈ Icc 1 m, A m k * (((k : ℝ) / (m + 1)) ^ t) ^ 2)
      atTop (𝓝 (∑ k ∈ Icc 1 m, A m k * (0 : ℝ) ^ 2)) := by
    refine tendsto_finsetSum _ (fun k hk => ?_)
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    have ha := base_pos m k hk1
    have hb := base_lt_one m k hkm
    have := tendsto_rpow_atTop_of_base_lt_one ((k : ℝ) / (m + 1)) (by linarith) hb
    exact (this.pow 2).const_mul _
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero] at hlim
  have hpos := A_top_pos m
  have hev := hlim.eventually (lt_mem_nhds (show -A m (m + 1) < 0 by linarith))
  obtain ⟨t, ht⟩ := hev.exists
  exact ⟨t, by rw [g_split]; linarith⟩

theorem g_somewhere_neg (m : ℕ) (hm : 2 ≤ m) : ∃ t, g m t < 0 := by
  set a : ℝ := (2 : ℕ) / ((m : ℝ) + 1) with ha_def
  have ha := base_pos m 2 (by norm_num)
  have hb := base_lt_one m 2 hm
  have hA2 := A_neg m 2 (le_refl _) hm
  have hAt := A_top_pos m
  set M : ℝ := A m (m + 1) / (-A m 2) + 1 with hM
  have hM1 : 1 < M := by
    have : 0 < A m (m + 1) / (-A m 2) := div_pos hAt (by linarith)
    linarith
  have hloga : Real.log a < 0 := Real.log_neg ha hb
  refine ⟨Real.log M / Real.log a, ?_⟩
  set t := Real.log M / Real.log a
  have hat : a ^ t = M := by
    rw [Real.rpow_def_of_pos ha, show Real.log a * t = Real.log M by
      rw [show t = Real.log M / Real.log a from rfl]; exact mul_div_cancel₀ _ hloga.ne]
    exact Real.exp_log (by linarith)
  -- every term with k ≤ m is ≤ 0, and the k = 2 term is A m 2 * M^2
  have hsum : (∑ k ∈ Icc 1 m, A m k * (((k : ℝ) / (m + 1)) ^ t) ^ 2) ≤ A m 2 * M ^ 2 := by
    have h2mem : 2 ∈ Icc 1 m := Finset.mem_Icc.mpr ⟨by norm_num, hm⟩
    have hnn : ∀ k ∈ Icc 1 m, 0 ≤ -(A m k * (((k : ℝ) / (m + 1)) ^ t) ^ 2) := by
      intro k hk
      obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
      have := A_nonpos m k (by omega) hk1 hkm
      have : 0 ≤ (((k : ℝ) / (m + 1)) ^ t) ^ 2 := by positivity
      nlinarith
    have := Finset.single_le_sum hnn h2mem
    rw [Finset.sum_neg_distrib] at this
    have e : A m 2 * ((((2 : ℕ) : ℝ) / (m + 1)) ^ t) ^ 2 = A m 2 * M ^ 2 := by
      rw [← hat]
    linarith
  have hMsq : M < M ^ 2 := by nlinarith
  have key : A m 2 * M ^ 2 < -A m (m + 1) := by
    have h1 : A m (m + 1) / (-A m 2) < M ^ 2 := by linarith
    have h2 : A m (m + 1) < M ^ 2 * (-A m 2) := by
      rwa [div_lt_iff₀ (by linarith)] at h1
    linarith
  rw [g_split]
  linarith

/-! ### Main theorem -/

/-- **IIS-N-00001, Step 0.** For every `m ≥ 2` there is a unique real `τ` with
`F τ (m+1) = F τ m`; the smaller block wins strictly below `τ`, the larger strictly above. -/
theorem crossing_unique (m : ℕ) (hm : 2 ≤ m) :
    ∃ τ : ℝ, F τ (m + 1) = F τ m ∧
      (∀ t, t < τ → F t (m + 1) < F t m) ∧
      (∀ t, τ < t → F t m < F t (m + 1)) ∧
      (∀ t, F t (m + 1) = F t m → t = τ) := by
  obtain ⟨t0, h0⟩ := g_somewhere_neg m hm
  obtain ⟨t1, h1⟩ := g_eventually_pos m
  have hmono := g_strictMono m hm
  have hlt : t0 < t1 := hmono.lt_iff_lt.mp (by linarith)
  have hivt := intermediate_value_Icc hlt.le (g_continuous m).continuousOn
  obtain ⟨τ, -, hτ⟩ := hivt (show (0 : ℝ) ∈ Set.Icc (g m t0) (g m t1) from ⟨h0.le, h1.le⟩)
  have hP : ∀ t : ℝ, 0 < (((m : ℝ) + 1) ^ t) ^ 2 := fun t => by
    have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have := Real.rpow_pos_of_pos this t
    positivity
  have hsign : ∀ t, F t (m + 1) - F t m = (((m : ℝ) + 1) ^ t) ^ 2 * g m t := diff_eq_g m
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · have := hsign τ
    rw [hτ, mul_zero] at this
    linarith
  · intro t ht
    have hg : g m t < 0 := hτ ▸ hmono ht
    have := hsign t
    have := mul_neg_of_pos_of_neg (hP t) hg
    linarith
  · intro t ht
    have hg : 0 < g m t := hτ ▸ hmono ht
    have := hsign t
    have := mul_pos (hP t) hg
    linarith
  · intro t ht
    have := hsign t
    rw [ht, sub_self] at this
    have hg : g m t = 0 := by
      rcases mul_eq_zero.mp this.symm with h | h
      · exact absurd h (hP t).ne'
      · exact h
    exact hmono.injective (hg.trans hτ.symm)

end N00001
