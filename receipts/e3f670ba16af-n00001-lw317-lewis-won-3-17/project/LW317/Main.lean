import LW317.Finite
import LW317.Analytic5

/-!
# Lewis–Won Conjecture 3.17

Lewis and Won (arXiv:2609.03081, §3.4) consider, for a positive integer `n`,
`LW n m = ∑_{k=1}^m (S(m,k) · k^(n-2m) · k!)^2` over `0 ≤ m` with `2m ≤ n` (their (3.1)), and `m_*`, the
positive solution of `n = log(m_*+1)/log(1+1/m_*) + 2 m_*`.

**Conjecture 3.17.** The maximum of (3.1) is attained when `m ∈ (m_*, m_*+2)`.

We prove: for every `n ≥ 4`, every maximizer lies in `(m_*, m_*+2)` (`lewis_won_3_17`);
`m_*` exists and is unique for `n ≥ 3` (`m_star_exists_unique`); and at `n = 3` the conjecture
fails, since `m_* = 1` and the only maximizer is `m = 1` (`lewis_won_3_17_fails_at_three`).
-/

open Real Finset

namespace LW317

open N00001

/-- The function defining `m_*`: `n = hR m_*`. -/
noncomputable def hR (x : ℝ) : ℝ := Real.log (x + 1) / Real.log (1 + 1 / x) + 2 * x

theorem hR_nat (k : ℕ) : hR (k : ℝ) = hfun k := by unfold hR hfun; ring

theorem hR_strictMonoOn : StrictMonoOn hR (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  unfold hR
  have hLx : 0 < Real.log (1 + 1 / x) := Real.log_pos (by have := one_div_pos.mpr hx; linarith)
  have hLy : 0 < Real.log (1 + 1 / y) := Real.log_pos (by have := one_div_pos.mpr hy; linarith)
  have hLxy : Real.log (1 + 1 / y) < Real.log (1 + 1 / x) := by
    apply Real.log_lt_log (by positivity)
    have := one_div_lt_one_div_of_lt hx hxy
    linarith
  have hax : 0 < Real.log (x + 1) := Real.log_pos (by linarith)
  have haxy : Real.log (x + 1) < Real.log (y + 1) := Real.log_lt_log (by linarith) (by linarith)
  have h1 : Real.log (x + 1) / Real.log (1 + 1 / x) < Real.log (y + 1) / Real.log (1 + 1 / x) :=
    div_lt_div_of_pos_right haxy hLx
  have h2 : Real.log (y + 1) / Real.log (1 + 1 / x) < Real.log (y + 1) / Real.log (1 + 1 / y) :=
    div_lt_div_of_pos_left (by linarith) hLy hLxy
  linarith

theorem hR_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : hR x ≤ hR y :=
  hR_strictMonoOn.monotoneOn hx (lt_of_lt_of_le hx hxy) hxy

/-- `F` of N00001 at an integer exponent is the cast of `LW`. -/
theorem F_eq_LW (n s : ℕ) (hs : 2 * s ≤ n) : F (n : ℝ) s = (LW n s : ℝ) := by
  unfold F LW
  push_cast
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have e : (n : ℝ) - 2 * (s : ℝ) = ((n - 2 * s : ℕ) : ℝ) := by
    rw [Nat.cast_sub hs]; push_cast; ring
  rw [e, Real.rpow_natCast]
  ring

/-! ### The upper endpoint -/

theorem below_crossing (s : ℕ) (hs : 2 ≤ s) {t : ℝ} (ht : F t (s + 1) < F t s) (u : ℝ) (hu : u ≤ t) :
    F u (s + 1) < F u s := by
  obtain ⟨τ, h0, hlt, hgt, _⟩ := crossing_unique s hs
  have htτ : t < τ := by
    by_contra hc; push_neg at hc
    rcases hc.lt_or_eq with h | h
    · linarith [hgt t h]
    · rw [h] at h0; linarith
  exact hlt u (lt_of_le_of_lt hu htτ)

/-- Integers `n ≤ h(s-1)` with `n ≥ 2s-2`: `s^(n-2s+2) ≤ s (s-1)^(n-2s+2)`. -/
theorem pow_of_le_h (s n : ℕ) (hs : 2 ≤ s) (hn : 2 * s - 2 ≤ n) (h : (n : ℝ) ≤ hR ((s : ℝ) - 1)) :
    s ^ (n - (2 * s - 2)) ≤ s * (s - 1) ^ (n - (2 * s - 2)) := by
  set e := n - (2 * s - 2) with he
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  obtain ⟨h1, _⟩ := L1_bounds (s : ℝ) hs'
  set L1 := Real.log (1 + 1 / ((s : ℝ) - 1))
  have hL0 : 0 < L1 := lt_of_lt_of_le (by positivity) h1
  have her : (e : ℝ) = (n : ℝ) - (2 * (s : ℝ) - 2) := by
    rw [he, Nat.cast_sub hn, Nat.cast_sub (by omega)]; push_cast; ring
  have hle : (e : ℝ) ≤ Real.log s / L1 := by
    unfold hR at h
    have : (s : ℝ) - 1 + 1 = s := by ring
    rw [this] at h
    rw [her]; linarith
  have hlog : (e : ℝ) * L1 ≤ Real.log s := by rwa [le_div_iff₀ hL0] at hle
  have hpow : (1 + 1 / ((s : ℝ) - 1)) ^ e ≤ s := by
    have hb : 0 < 1 + 1 / ((s : ℝ) - 1) := by positivity
    have h' : Real.log ((1 + 1 / ((s : ℝ) - 1)) ^ e) ≤ Real.log s := by
      rw [Real.log_pow]; exact hlog
    exact (Real.log_le_log_iff (by positivity) (by linarith)).mp h'
  have e1 : (1 + 1 / ((s : ℝ) - 1)) ^ e = (s : ℝ) ^ e / ((s : ℝ) - 1) ^ e := by
    rw [← div_pow]; congr 1; field_simp; ring
  rw [e1, div_le_iff₀ (by positivity)] at hpow
  have hc : (((s - 1 : ℕ) : ℝ)) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have : ((s ^ e : ℕ) : ℝ) ≤ ((s * (s - 1) ^ e : ℕ) : ℝ) := by
    push_cast; rw [hc]; linarith
  exact_mod_cast this

/-- **Upper step.** For `s ≥ 2` and integers `2s+2 ≤ n ≤ h(s-1)`: `LW n (s+1) < LW n s`. -/
theorem upper_step (s n : ℕ) (hs : 2 ≤ s) (hn : 2 * s + 2 ≤ n) (h : (n : ℝ) ≤ hR ((s : ℝ) - 1)) :
    LW n (s + 1) < LW n s := by
  suffices hF : F (n : ℝ) (s + 1) < F (n : ℝ) s by
    rw [F_eq_LW n (s + 1) (by omega), F_eq_LW n s (by omega)] at hF
    exact_mod_cast hF
  rcases Nat.lt_or_ge s 128 with hsm | hsm
  · obtain ⟨e, he1, he2⟩ := finite_rows s hs (by omega)
    set n0 := 2 * s - 2 + e
    have hnn0 : n ≤ n0 := by
      by_contra hc; push_neg at hc
      have hp := pow_of_le_h s n hs (by omega) h
      set e' := n - (2 * s - 2)
      have he' : e + 1 ≤ e' := by omega
      obtain ⟨k, hk⟩ : ∃ k, e' = e + 1 + k := ⟨e' - (e + 1), by omega⟩
      rw [hk, pow_add s (e + 1) k, pow_add (s - 1) (e + 1) k] at hp
      have hsk : (s - 1) ^ k ≤ s ^ k := Nat.pow_le_pow_left (by omega) k
      have : s * (s - 1) ^ (e + 1) * (s - 1) ^ k < s ^ (e + 1) * s ^ k := by
        calc s * (s - 1) ^ (e + 1) * (s - 1) ^ k < s ^ (e + 1) * (s - 1) ^ k :=
              Nat.mul_lt_mul_of_pos_right he1 (pow_pos (by omega : 0 < s - 1) k)
          _ ≤ s ^ (e + 1) * s ^ k := Nat.mul_le_mul_left _ hsk
      have h3 : s * (s - 1) ^ (e + 1) * (s - 1) ^ k = s * ((s - 1) ^ (e + 1) * (s - 1) ^ k) := by ring
      rw [h3] at this
      exact absurd hp (not_le.mpr this)
    have hLW := he2 (by omega)
    have hF0 : F (n0 : ℝ) (s + 1) < F (n0 : ℝ) s := by
      rw [F_eq_LW n0 (s + 1) (by omega), F_eq_LW n0 s (by omega)]
      exact_mod_cast hLW
    exact below_crossing s hs hF0 n (by exact_mod_cast hnn0)
  · have hL := large_rows s hsm
    refine below_crossing s hs hL n ?_
    rw [← hR_nat]
    have : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; exact h

/-! ### The lower endpoint -/

theorem LW_zero (n : ℕ) : LW n 0 = 0 := by simp [LW]

theorem LW_one (n : ℕ) : LW n 1 = 1 := by simp [LW, Nat.stirlingSecond_self]

/-- **Lower step.** If `1 ≤ m`, `n ≥ 4` and `hR m ≤ n`, then `m+1` is feasible and beats `m`. -/
theorem lower_step (n m : ℕ) (hn : 4 ≤ n) (hm : 1 ≤ m) (h : hR (m : ℝ) ≤ n) :
    2 * (m + 1) ≤ n ∧ LW n m < LW n (m + 1) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set L := Real.log (1 + 1 / (m : ℝ)) with hL
  have hb : 1 < 1 + 1 / (m : ℝ) := by have := one_div_pos.mpr hm0; linarith
  have hL0 : 0 < L := Real.log_pos hb
  have hlogm : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos (by linarith)
  have hratio : 1 ≤ Real.log ((m : ℝ) + 1) / L := by
    rw [le_div_iff₀ hL0, one_mul]
    apply Real.log_le_log (by positivity)
    have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm0]; exact hm'
    linarith
  unfold hR at h
  -- feasibility of m+1
  have hfeas : 2 * (m + 1) ≤ n := by
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · have : m = 1 := by omega
      subst this; omega
    · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast h2
      have hstrict : 1 < Real.log ((m : ℝ) + 1) / L := by
        rw [lt_div_iff₀ hL0, one_mul]
        apply Real.log_lt_log (by positivity)
        have : 1 / (m : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hm0 (by norm_num)]; linarith
        linarith
      have : (2 * (m : ℝ) + 1) < n := by linarith
      have : 2 * m + 1 < n := by exact_mod_cast this
      omega
  refine ⟨hfeas, ?_⟩
  set N := n - 2 * m with hN
  have hN2 : 2 ≤ N := by omega
  have hNr : (N : ℝ) = (n : ℝ) - 2 * m := by rw [hN, Nat.cast_sub (by omega)]; push_cast; ring
  -- (1+1/m)^N ≥ m+1
  have hpowm : (m : ℝ) + 1 ≤ (1 + 1 / (m : ℝ)) ^ N := by
    have hlog : Real.log ((m : ℝ) + 1) ≤ N * L := by
      have : Real.log ((m : ℝ) + 1) / L ≤ N := by rw [hNr]; linarith
      rwa [div_le_iff₀ hL0] at this
    have h' : Real.log ((m : ℝ) + 1) ≤ Real.log ((1 + 1 / (m : ℝ)) ^ N) := by
      rw [Real.log_pow]; exact hlog
    exact (Real.log_le_log_iff (by linarith) (by positivity)).mp h'
  -- termwise comparison
  have hterm : ∀ k ∈ Icc 1 m,
      (Nat.stirlingSecond m k * k ^ (n - 2 * m) * k.factorial) ^ 2 ≤
        (Nat.stirlingSecond (m + 1) (k + 1) * (k + 1) ^ (n - 2 * (m + 1)) * (k + 1).factorial) ^ 2 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    apply Nat.pow_le_pow_left
    have hS : Nat.stirlingSecond m k ≤ Nat.stirlingSecond (m + 1) (k + 1) := by
      rw [Nat.stirlingSecond_succ_succ]; omega
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk.2
    have hk0 : (0 : ℝ) < k := by linarith
    -- k^N ≤ (k+1)^(N-1)
    have hpow : k ^ N ≤ (k + 1) ^ (N - 1) := by
      have h1 : (1 + 1 / (m : ℝ)) ^ N ≤ (1 + 1 / (k : ℝ)) ^ N := by
        apply pow_le_pow_left₀ (by positivity)
        have := one_div_le_one_div_of_le hk0 hkm
        linarith
      have h2 : (k : ℝ) + 1 ≤ (1 + 1 / (k : ℝ)) ^ N := by linarith
      have e1 : (1 + 1 / (k : ℝ)) ^ N = ((k : ℝ) + 1) ^ N / (k : ℝ) ^ N := by
        rw [← div_pow]; congr 1; field_simp
      rw [e1, le_div_iff₀ (by positivity)] at h2
      have e2 : ((k : ℝ) + 1) ^ N = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (N - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e2] at h2
      have h3 : (k : ℝ) ^ N ≤ ((k : ℝ) + 1) ^ (N - 1) :=
        le_of_mul_le_mul_left h2 (by linarith : (0 : ℝ) < (k : ℝ) + 1)
      exact_mod_cast h3
    have hNe : n - 2 * (m + 1) = N - 2 := by omega
    rw [hNe]
    have hfac : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have hcomb : k ^ N * k.factorial ≤ (k + 1) ^ (N - 2) * (k + 1).factorial := by
      rw [hfac]
      have : (k + 1) ^ (N - 1) = (k + 1) ^ (N - 2) * (k + 1) := by
        rw [← pow_succ]; congr 1; omega
      calc k ^ N * k.factorial ≤ (k + 1) ^ (N - 1) * k.factorial := Nat.mul_le_mul_right _ hpow
        _ = (k + 1) ^ (N - 2) * ((k + 1) * k.factorial) := by rw [this]; ring
    calc Nat.stirlingSecond m k * k ^ N * k.factorial
        = Nat.stirlingSecond m k * (k ^ N * k.factorial) := by ring
      _ ≤ Nat.stirlingSecond (m + 1) (k + 1) * ((k + 1) ^ (N - 2) * (k + 1).factorial) :=
          Nat.mul_le_mul hS hcomb
      _ = Nat.stirlingSecond (m + 1) (k + 1) * (k + 1) ^ (N - 2) * (k + 1).factorial := by ring
  -- reindex the larger sum
  have hsplit : LW n (m + 1) =
      (Nat.stirlingSecond (m + 1) 1 * 1 ^ (n - 2 * (m + 1)) * Nat.factorial 1) ^ 2 +
        ∑ k ∈ Icc 1 m, (Nat.stirlingSecond (m + 1) (k + 1) * (k + 1) ^ (n - 2 * (m + 1)) *
          (k + 1).factorial) ^ 2 := by
    unfold LW
    have hI : Icc 1 (m + 1) = insert 1 (Icc 2 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp)]
    congr 1
    have hmap : (Icc 1 m).map (addRightEmbedding 1) = Icc 2 (m + 1) := by
      rw [Finset.map_add_right_Icc]
    rw [← hmap, Finset.sum_map]
    rfl
  have hS1 : Nat.stirlingSecond (m + 1) 1 = 1 := Nat.stirlingSecond_one_right m
  rw [hsplit, hS1]
  simp only [one_pow, mul_one, Nat.factorial_one]
  have := Finset.sum_le_sum hterm
  unfold LW
  omega

/-! ### The theorem -/

/-- **Lewis–Won Conjecture 3.17 for `n ≥ 4`.** Every maximizer `m` of (3.1) satisfies
`m_* < m < m_* + 2`, where `m_* > 0` solves `n = log(m_*+1)/log(1+1/m_*) + 2 m_*`. -/
theorem lewis_won_3_17 (n : ℕ) (hn : 4 ≤ n) (x : ℝ) (hx : 0 < x) (hxn : hR x = n)
    (m : ℕ) (hm : 2 * m ≤ n) (hmax : ∀ m' : ℕ, 2 * m' ≤ n → LW n m' ≤ LW n m) :
    x < m ∧ (m : ℝ) < x + 2 := by
  constructor
  · by_contra hc; push_neg at hc
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · have := hmax 1 (by omega)
      rw [LW_one, LW_zero] at this; omega
    · have hmR : hR (m : ℝ) ≤ n := by
        rw [← hxn]; exact hR_mono (by exact_mod_cast hm1) hc
      obtain ⟨hf, hlt⟩ := lower_step n m hn hm1 hmR
      have := hmax (m + 1) hf
      omega
  · by_contra hc; push_neg at hc
    have hm3 : 3 ≤ m := by
      have : (2 : ℝ) < m := by linarith
      have : 2 < m := by exact_mod_cast this
      omega
    set s := m - 1 with hs
    have hsm : m = s + 1 := by omega
    have hle : (n : ℝ) ≤ hR ((s : ℝ) - 1) := by
      rw [← hxn]
      apply hR_mono hx
      have : (s : ℝ) = (m : ℝ) - 1 := by rw [hs, Nat.cast_sub (by omega)]; push_cast; ring
      linarith
    have hup := upper_step s n (by omega) (by omega) hle
    rw [← hsm] at hup
    have := hmax s (by omega)
    omega

/-- `m_*` exists and is unique for `n ≥ 3`. -/
theorem m_star_exists_unique (n : ℕ) (hn : 3 ≤ n) : ∃! x : ℝ, 0 < x ∧ hR x = n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hcont : ContinuousOn hR (Set.Icc (1 / 2) n) := by
    unfold hR
    apply ContinuousOn.add _ (continuousOn_const.mul continuousOn_id)
    apply ContinuousOn.div
    · exact (continuousOn_id.add continuousOn_const).log (fun x hx => by
        rw [Set.mem_Icc] at hx; exact ne_of_gt (show (0 : ℝ) < x + 1 by linarith))
    · apply ContinuousOn.log
      · exact continuousOn_const.add (continuousOn_const.div continuousOn_id (fun x hx => by
          rw [Set.mem_Icc] at hx; exact ne_of_gt (by linarith)))
      · intro x hx; simp only [Set.mem_Icc] at hx
        have : 0 < 1 / x := one_div_pos.mpr (by linarith)
        linarith
    · intro x hx; simp only [Set.mem_Icc] at hx
      exact (Real.log_pos (by have : 0 < 1 / x := one_div_pos.mpr (by linarith); linarith)).ne'
  have hlo : hR (1 / 2) ≤ n := by
    unfold hR
    have h1 : Real.log (1 / 2 + 1) ≤ Real.log (1 + 1 / (1 / 2)) :=
      Real.log_le_log (by norm_num) (by norm_num)
    have h2 : 0 < Real.log (1 + 1 / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
    have : Real.log (1 / 2 + 1) / Real.log (1 + 1 / (1 / 2)) ≤ 1 := by
      rw [div_le_one h2]; exact h1
    linarith
  have hhi : (n : ℝ) ≤ hR n := by
    unfold hR
    have h1 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (1 + 1 / (n : ℝ)) := Real.log_nonneg (by
      have : 0 ≤ 1 / (n : ℝ) := by positivity
      linarith)
    have : 0 ≤ Real.log ((n : ℝ) + 1) / Real.log (1 + 1 / (n : ℝ)) := div_nonneg h1 h2
    linarith
  obtain ⟨x, hx, hxv⟩ := intermediate_value_Icc (by linarith) hcont ⟨hlo, hhi⟩
  refine ⟨x, ⟨by linarith [hx.1], hxv⟩, fun y ⟨hy, hyv⟩ => ?_⟩
  exact hR_strictMonoOn.injOn hy (show (0 : ℝ) < x by linarith [hx.1]) (hyv.trans hxv.symm)

/-- At `n = 3` the conjecture fails: `m_* = 1`, and `m = 1` is the only maximizer. -/
theorem lewis_won_3_17_fails_at_three :
    hR 1 = 3 ∧ (∀ m', 2 * m' ≤ 3 → LW 3 m' ≤ LW 3 1) ∧ (∀ m', 2 * m' ≤ 3 → LW 3 m' = LW 3 1 → m' = 1) ∧
      ¬ ((1 : ℝ) < (1 : ℕ)) := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · unfold hR
    have : Real.log (1 + 1 : ℝ) / Real.log (1 + 1 / 1) = 1 := by
      norm_num
    rw [this]; norm_num
  · intro m' hm'
    have : m' ≤ 1 := by omega
    interval_cases m' <;> simp [LW_zero, LW_one]
  · intro m' hm' h
    have : m' ≤ 1 := by omega
    interval_cases m'
    · rw [LW_zero, LW_one] at h; omega
    · rfl

end LW317
