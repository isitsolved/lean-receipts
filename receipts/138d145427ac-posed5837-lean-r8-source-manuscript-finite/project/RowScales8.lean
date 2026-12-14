import RowUniform8

/-! §§8–14. For H = ceil(log² M), all powers of M are moderate at
H, while M exp(-M/20) is negligible at H⁴. This verifies both sets
of analytic error assumptions uniformly along every unbounded family. -/
noncomputable section
open Real Filter Trinomial.RationalTail
namespace Trinomial.FiniteApplication
variable {M b : ℝ} {H : ℕ}

lemma log_eight_bound (hm : 1 ≤ M) (hb : 1 ≤ b)
    (hH : H = ⌈(log M)^2⌉₊) (hl : 1 ≤ log M)
    (ht : 20*(16*log b+1)*(Nat.factorial 9:ℝ) ≤ log M) :
    b^(H^4)*(M/exp (M/20)) ≤ 1 := by
  have hM : 0 < M := by linarith
  have hbp : 0 < b := by linarith
  have hbp' := log_nonneg hb
  have hx : 0 < log M := by linarith
  have hhi : (H:ℝ) ≤ 2*(log M)^2 := by
    rw [hH];nlinarith [Nat.ceil_lt_add_one (sq_nonneg (log M))]
  have h4 : ((H^4:ℕ):ℝ) ≤ 16*log M^8 := by
    rw [Nat.cast_pow]
    calc
      _ ≤ (2*log M^2)^4 := by gcongr
      _ = _ := by ring
  have hf : (0:ℝ) < Nat.factorial 9 := by exact_mod_cast Nat.factorial_pos _
  have ht' := mul_le_mul_of_nonneg_right ht (pow_nonneg hx.le 8)
  have hf' := Real.pow_div_factorial_le_exp (log M) hx.le 9
  rw [exp_log hM,div_le_iff₀ hf] at hf'
  have hm' : (16*log b+1)*(log M)^8 ≤ M/20 := by
    apply le_of_mul_le_mul_right _ hf
    calc
      _ = 20*(16*log b+1)*(Nat.factorial 9:ℝ)*log M^8 / 20 := by ring
      _ ≤ (log M * log M ^ 8)/20 := by gcongr
      _ = log M^9/20 := by ring
      _ ≤ M*Nat.factorial 9/20 := by gcongr
      _ = _ := by ring
  rw [← mul_div_assoc,div_le_one (exp_pos _),← log_le_iff_le_exp (by positivity),
    log_mul (by positivity) hM.ne',log_pow]
  linarith [mul_le_mul_of_nonneg_right h4 hbp',le_self_pow₀ hl (show (8:ℕ) ≠ 0 by decide)]

lemma poly_at_H (hm : 1 ≤ M) (hH : H = ⌈(log M)^2⌉₊) (n : ℕ)
    (hl : (n:ℝ) ≤ log M) : M^n ≤ (exp 1)^H := by
  have hm0 : 0 < M := by linarith
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,log_exp,mul_one,hH]
  exact (show (n:ℝ)*log M ≤ log M^2 by rw [sq];gcongr;exact log_nonneg hm).trans
    (Nat.le_ceil _)

variable {Z : ℕ → TraceWindow}

lemma Ready.ell_bound {z : TraceWindow} (hz : Ready z) :
    z.ℓ ≤ Mlog z.N^2 ∧ z.ℓ⁻¹ ≤ Mlog z.N := by
  have := hz.big
  refine ⟨hz.ell.trans ?_,hz.invEll.trans (by linarith)⟩
  rw [sq];gcongr;linarith

theorem ready_scales (hz : ∀ i, Ready (Z i)) (hx : ∀ i : ℕ, (i:ℝ) ≤ log (Mlog (Z i).N)) :
    WindowScales atTop Z := by
  have hM (i : ℕ) : 1 ≤ Mlog (Z i).N := by linarith [(hz i).big]
  have ht : Tendsto (fun i => (Z i).H) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro i
    change i ≤ (Z i).H
    by_cases hi : i = 0
    · omega
    have hl : 1 ≤ log (Mlog (Z i).N) := le_trans (by exact_mod_cast (by omega : 1 ≤ i) : 1 ≤ (i:ℝ)) (hx i)
    have h : (i:ℝ) ≤ ((Z i).H:ℝ) := (hx i).trans
      ((le_self_pow₀ hl (by decide : (2:ℕ) ≠ 0)).trans (by rw [(hz i).scale];exact Nat.le_ceil _))
    exact_mod_cast h
  have hp (f : ℕ → ℝ) (n : ℕ) (hf : ∀ i, |f i| ≤ Mlog (Z i).N^n) :
      moderateH atTop (fun i => (Z i).H) f := by
    refine ⟨exp 1,one_le_exp_iff.mpr (by norm_num),?_⟩
    filter_upwards [eventually_ge_atTop n] with i hi
    exact (hf i).trans (poly_at_H (hM i) (hz i).scale n
      (le_trans (by exact_mod_cast hi : (n:ℝ) ≤ i) (hx i)))
  have he (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ Mlog (Z i).N/exp (Mlog (Z i).N/20)) :
      negligible atTop (fun i => (Z i).H) f := by
    intro b hb
    obtain ⟨j,hj⟩ := exists_nat_gt (20*(16*log b+1)*(Nat.factorial 9:ℝ))
    filter_upwards [eventually_ge_atTop (max j 1)] with i hi
    have h1 : 1 ≤ log (Mlog (Z i).N) := le_trans (by exact_mod_cast (by omega : 1 ≤ i) : 1 ≤ (i:ℝ)) (hx i)
    have h2 : (j:ℝ) ≤ log (Mlog (Z i).N) := le_trans (by exact_mod_cast (by omega : j ≤ i) : (j:ℝ) ≤ i) (hx i)
    exact (mul_le_mul_of_nonneg_left (hf i) (pow_nonneg (by linarith : 0 ≤ b) _)).trans
      (log_eight_bound (hM i) hb (hz i).scale h1 (hj.le.trans h2))
  refine ⟨ht,hp _ 8 ?_,(hp _ 2 ?_).toModerate,hp _ 1 ?_,hp _ 42 ?_,he _ ?_,he _ ?_⟩
  · intro i;rw [abs_of_nonneg (Z i).hU];exact (hz i).base
  · intro i;rw [abs_of_pos (Z i).hl];exact (hz i).ell_bound.1
  · intro i;rw [abs_of_pos (inv_pos.mpr (Z i).hl),pow_one];exact (hz i).ell_bound.2
  · intro i;rw [abs_of_pos (inv_pos.mpr (Z i).hc)];exact (hz i).invC
  · intro i;rw [abs_of_pos (inv_pos.mpr (Z i).hL)];exact (hz i).invL
  · intro i;rw [abs_of_nonneg (Z i).hε];exact (hz i).eps

#print axioms ready_scales
end Trinomial.FiniteApplication
