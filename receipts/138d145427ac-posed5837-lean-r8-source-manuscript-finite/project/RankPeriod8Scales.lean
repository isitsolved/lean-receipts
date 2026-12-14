import RankPeriod8Selected

/-! The §7 determinant threshold also controls the size of the
§8 short interval. Only the logarithmic threshold is used here. -/
noncomputable section
namespace Trinomial.PeriodTwelve.RankEight
open Polynomial Real Trinomial.FiniteApplication Trinomial.RankWindow

variable {M : ℝ} {H : ℕ}

theorem log_threshold (ht : rankThreshold < (1/(1920*exp 1))^2 * log M) :
    1000 ≤ log M := by
  have hfac : 1 ≤ (Nat.factorial 65:ℝ) := by exact_mod_cast Nat.factorial_pos 65
  have h0 : 1000 ≤ rankThreshold := by unfold rankThreshold;linarith
  have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have h2 : 1/(1920*exp 1) ≤ 1 := by rw [div_le_iff₀ (by positivity)];linarith
  have h3 : (1/(1920*exp 1))^2 ≤ 1 := pow_le_one₀ (by positivity) h2
  have h4 : 0 ≤ log M := by
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (1/(1920*exp 1))^2*log M) (by positivity)
  exact h0.trans (ht.le.trans (mul_le_of_le_one_left h4 h3))

theorem big_of_log (hm : 0 < M) (hlog : 1000 ≤ log M) : 100000000 ≤ M := by
  have he := Real.pow_div_factorial_le_exp (log M) (by linarith) 4
  rw [Real.exp_log hm] at he
  apply le_trans _ he
  have h : (1000:ℝ)^4 ≤ (log M)^4 := by gcongr
  norm_num [Nat.factorial]
  linarith

theorem short_scales (hm : 0 < M) (hlog : 1000 ≤ log M)
    (hH : H = ⌈(log M)^2⌉₊) :
    90 ≤ H ∧ ((H^6:ℕ):ℝ) ≤ M^2 ∧ M^40 + 1 ≤ (2:ℝ)^H := by
  have h1 : (log M)^2 ≤ H := by rw [hH];exact Nat.le_ceil _
  have h2 : (H:ℝ) ≤ 2*(log M)^2 := by
    rw [hH]
    nlinarith [Nat.ceil_lt_add_one (sq_nonneg (log M))]
  have hl : 0 ≤ log M := by linarith
  have h3 : 1 ≤ M := by linarith [big_of_log hm hlog]
  refine ⟨by exact_mod_cast (show 90 ≤ (H:ℝ) by nlinarith),?_,?_⟩
  · have he := Real.pow_div_factorial_le_exp (log M) hl 12
    rw [Real.exp_log hm] at he
    have hf : (0:ℝ) < Nat.factorial 12 := by exact_mod_cast Nat.factorial_pos _
    rw [div_le_iff₀ hf] at he
    have hg : (8:ℝ)*Nat.factorial 12 ≤ (log M)^6 := by
      exact le_trans (by norm_num [Nat.factorial] : (8:ℝ)*Nat.factorial 12 ≤ 1000^6)
        (pow_le_pow_left₀ (by norm_num) hlog _)
    have hh : (H:ℝ)^3 ≤ M := by
      apply le_of_mul_le_mul_right _ hf
      calc
        _ ≤ (2*(log M)^2)^3 * Nat.factorial 12 := by gcongr
        _ = (8*Nat.factorial 12)*(log M)^6 := by ring
        _ ≤ (log M)^6*(log M)^6 := mul_le_mul_of_nonneg_right hg (by positivity)
        _ = (log M)^12 := by ring
        _ ≤ _ := he
    rw [Nat.cast_pow,show 6=3*2 by rfl,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hh _
  · have he : M^41 ≤ (2:ℝ)^H := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow,Real.log_pow]
      have hhalf := Trinomial.FinalWindow.log_half (le_refl (2:ℝ))
      norm_num
      nlinarith
    apply le_trans _ he
    rw [pow_succ]
    nlinarith [one_le_pow₀ h3 (n:=40),big_of_log hm hlog]

variable {p N k L E r u : ℕ} {σ : ℤ} {A B : ℤ[X]}

theorem window_of_threshold (hr : (p,σ,N,k) ∈ remaining)
    (f : Selected p σ N k A B L E r u)
    (ht : rankThreshold < (1/(1920*exp 1))^2 * log (Mlog N))
    (hH : H = ⌈(log (Mlog N))^2⌉₊) :
    90 ≤ H ∧ Mlog N^40+|traceCenter B N| ≤ (2:ℝ)^H ∧
      ∃ U, UniformWindow p N k L E r (H^6) σ B U := by
  have hN : 1 ≤ N := hr.2.2.1
  have hm : 0 < Mlog N := by
    unfold Mlog
    apply Real.log_pos
    have h : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hg := log_threshold ht
  obtain ⟨h90,hj,hb⟩ := short_scales hm hg hH
  have h1 : |traceCenter B N| ≤ 1 := by
    unfold traceCenter
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
    exact le_trans (by exact_mod_cast f.chosen.small : (B.natDegree:ℝ) ≤ N) (by linarith)
  exact ⟨h90,(add_le_add le_rfl h1).trans hb,UniformWindow.of_selected hr (big_of_log hm hg) f hj⟩

#print axioms log_threshold
#print axioms short_scales
#print axioms window_of_threshold
end Trinomial.PeriodTwelve.RankEight

