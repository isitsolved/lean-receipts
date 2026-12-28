import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit estimates in Sections 2 and 3

The estimate for the integral term T uses a quadratic exponential bound.
The zeta tail is squeezed between two telescoping sums. Both arguments
work directly with real-valued expressions, with no rounded evaluations.
-/

open Set Real

noncomputable section
namespace Gao

/-- The periodic remainder uses this polynomial on the fractional part. -/
def bernoulliThree (t : ℝ) : ℝ := t ^ 3 - 3 * t ^ 2 / 2 + t / 2

theorem bernoulliThree_bound {t : ℝ} (ht : t ∈ Icc 0 1) :
    |bernoulliThree t| < 1 / 20 := by
  have hp : 0 ≤ 1 / 3 - (t - 1 / 2) ^ 2 := by
    linarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have h : bernoulliThree t ^ 2 ≤ 1 / 432 := by
    unfold bernoulliThree
    linarith only [mul_nonneg hp (sq_nonneg ((t - 1 / 2) ^ 2 - 1 / 12))]
  rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 20), sq_abs]
  linarith only [h]

theorem bernoulliThree_fract_bound (x : ℝ) :
    |bernoulliThree (Int.fract x)| < 1 / 20 :=
  bernoulliThree_bound ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

theorem third_derivative_margin :
    0 < 6 / 16 - log 2 ^ 3 / 2 - 3 / 16 := by
  have h := pow_le_pow_left₀ (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) log_two_lt_d9.le 3
  linarith only [h]

theorem log_three_gt : (1.08 : ℝ) < log 3 := by
  have h := Real.sum_range_le_log_div (x := 1 / 2) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

/-- The elementary contribution to the endpoint curvature. -/
def curvatureT (q : ℝ) : ℝ := log q ^ 2 / 2 - ∫ x in (1 : ℝ)..q, log x ^ 2

private theorem log_sq_primitive {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => y * ((log y - 1) ^ 2 + 1)) (log x ^ 2) x := by
  have h := (hasDerivAt_id' x).mul
    ((((Real.hasDerivAt_log hx.ne').sub_const 1).fun_pow 2).add_const 1)
  convert h using 1
  field_simp
  ring

theorem curvatureT_eq {q : ℝ} (hq : 1 ≤ q) :
    curvatureT q = log q ^ 2 / 2 - q * ((log q - 1) ^ 2 + 1) + 2 := by
  have hp : ∀ x ∈ Icc 1 q, 0 < x := fun _ hx => zero_lt_one.trans_le hx.1
  have hi : ContinuousOn (fun x => log x ^ 2) (Icc 1 q) :=
    fun x hx => ((Real.continuousAt_log (hp x hx).ne').pow 2).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => y * ((log y - 1) ^ 2 + 1)) (f' := fun x => log x ^ 2)
    (a := 1) (b := q)
    (fun x hx => log_sq_primitive (hp x (by rwa [uIcc_of_le hq] at hx)))
    (hi.intervalIntegrable_of_Icc hq)
  rw [curvatureT, he]
  simp only [log_one]
  ring

/-- A direct estimate bypasses a case split at the stationary point of T. -/
theorem curvatureT_lower {q : ℝ} (hq : q ∈ Icc 1 (exp 1)) :
    5 / 2 - exp 1 ≤ curvatureT q := by
  have hpos := zero_lt_one.trans_le hq.1
  have hlog : log q ≤ 1 := (log_le_iff_le_exp hpos).mpr hq.2
  have h := quadratic_le_exp_of_nonneg (sub_nonneg.mpr hlog)
  rw [exp_sub, exp_log hpos, le_div_iff₀ hpos] at h
  have hp := mul_nonneg (sub_nonneg.mpr hq.1)
    (sub_nonneg.mpr (pow_le_pow_left₀ (log_nonneg hq.1) hlog 2))
  rw [curvatureT_eq hq.1]
  linarith only [h, hp]

theorem curvatureT_three :
    curvatureT 3 = -0.4 - 2.5 * (log 3 - 1.2) ^ 2 := by
  rw [curvatureT_eq (by norm_num : (1 : ℝ) ≤ 3)]
  ring

theorem log_div_six_mul_lt {q : ℝ} (hq : 0 < q) :
    log q / (6 * q) < 0.062 := by
  have h := exp_one_mul_le_exp (x := log q)
  rw [exp_log hq] at h
  have he : 1 < 0.372 * exp 1 := by linarith only [exp_one_gt_d9]
  rw [div_lt_iff₀ (by positivity : 0 < 6 * q)]
  apply lt_of_mul_lt_mul_left _ (exp_pos 1).le
  linarith only [h, mul_lt_mul_of_pos_right he hq]

theorem curvature_derivative_margin {q : ℝ} (hq : exp 1 ≤ q) :
    log q / q - log q ^ 2 / 2 < 0 := by
  have hp := (exp_pos 1).trans_le hq
  have hl := (le_log_iff_exp_le hp).mpr hq
  have hq' := exp_one_gt_two.trans_le hq
  have hm : 2 < q * log q := by
    linarith only [hq', mul_le_mul_of_nonneg_left hl hp.le]
  rw [sub_neg, div_lt_iff₀ hp]
  linarith only [mul_lt_mul_of_pos_right hm (zero_lt_one.trans_le hl)]

/-- Comparison weights for the cubic reciprocal series. -/
private theorem hasSum_weight_diff (k : ℕ) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + k) ^ 2 / 2 -
      1 / (n + 1 + (k : ℝ)) ^ 2 / 2) (1 / (k : ℝ) ^ 2 / 2) := by
  let w := fun n : ℕ => 1 / ((n : ℝ) + k) ^ 2 / 2
  have hs : Summable w := by
    have hs₂ := Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))
    simpa [w] using ((summable_nat_add_iff k).mpr hs₂).div_const 2
  have he := hs.hasSum.sub ((summable_nat_add_iff 1).mpr hs).hasSum
  rw [hs.tsum_eq_zero_add, add_sub_cancel_right] at he
  simpa [w] using he

private theorem cubic_weight_lower {x : ℝ} (hx : 0 < x) :
    1 / x ^ 2 / 2 - 1 / (x + 1) ^ 2 / 2 ≤ 1 / x ^ 3 := by
  field_simp
  linarith only [hx]

private theorem cubic_weight_upper {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ^ 3 ≤ 1 / x ^ 2 / 2 - 1 / (x + 1) ^ 2 / 2 := by
  field_simp
  linarith only [hx]

/-- The tail after the first four positive terms. -/
theorem cubic_tail_bounds :
    (1 : ℝ) / 50 ≤ (∑' n : ℕ, 1 / (((n + 5 : ℕ) : ℝ) ^ 3)) ∧
    (∑' n : ℕ, 1 / (((n + 5 : ℕ) : ℝ) ^ 3)) ≤ 1 / 32 := by
  have hs := (summable_nat_add_iff 5).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (3 : ℕ)))
  constructor
  · convert hasSum_le _ (hasSum_weight_diff 5) hs.hasSum using 1
    · norm_num
    · intro n
      push_cast
      rw [add_right_comm (n : ℝ) 1 5]
      exact cubic_weight_lower (by positivity)
  · convert hasSum_le _ hs.hasSum (hasSum_weight_diff 4) using 1
    · norm_num
    · intro n
      push_cast
      rw [add_right_comm (n : ℝ) 1 4, show (n : ℝ) + 5 = n + 4 + 1 by ring]
      exact cubic_weight_upper (by positivity)

theorem riemannZeta_three_real :
    riemannZeta 3 = Complex.ofReal (∑' n : ℕ, 1 / (n : ℝ) ^ 3) := by
  rw [Complex.ofReal_tsum]
  simpa using zeta_nat_eq_tsum_of_gt_one (k := 3) (by decide)

theorem zeta_three_bounds :
    0.38 < 2 * ((riemannZeta 3).re - 1) ∧ 2 * ((riemannZeta 3).re - 1) < 0.42 := by
  have hs := Real.summable_one_div_nat_pow.mpr (by decide : 1 < (3 : ℕ))
  rw [riemannZeta_three_real, Complex.ofReal_re, ← hs.sum_add_tsum_nat_add 5]
  have ht := cubic_tail_bounds
  norm_num [Finset.sum_range_succ] at ht ⊢
  constructor <;> linarith only [ht.1, ht.2]

/-- Section 3's expression for D, with an explicit scalar remainder.
An identification of this expression with a special function's derivative
is a separate analytic step. -/
def curvatureExpr (q r : ℝ) : ℝ :=
  2 * ((riemannZeta 3).re - 1) + curvatureT q - log q / (6 * q) + r

theorem curvatureExpr_pos {q r : ℝ} (hq : q ∈ Icc 1 (exp 1)) (hr : |r| ≤ 1 / 30) :
    0 < curvatureExpr q r := by
  unfold curvatureExpr
  linarith only [zeta_three_bounds.1, curvatureT_lower hq, exp_one_lt_d9,
    log_div_six_mul_lt (zero_lt_one.trans_le hq.1), (abs_le.mp hr).1]

theorem curvatureExpr_one_gt {r : ℝ} (hr : |r| ≤ 1 / 30) :
    1 / 3 < curvatureExpr 1 r := by
  rw [curvatureExpr, curvatureT_eq le_rfl, log_one]
  linarith only [zeta_three_bounds.1, (abs_le.mp hr).1]

theorem curvatureExpr_three_neg {r : ℝ} (hr : |r| ≤ 1 / 30) :
    curvatureExpr 3 r < 0 := by
  rw [curvatureExpr, curvatureT_three]
  linarith only [zeta_three_bounds.2, log_three_gt, (abs_le.mp hr).2, sq_nonneg (log 3 - 1.2)]


section LogMoments

open Filter MeasureTheory Topology

/-- The weights Iⱼ used for differentiation of the remainder. -/
def logWeight (j : ℕ) (x : ℝ) : ℝ := log x ^ j / x ^ 3

private theorem log_pow_div_tendsto (k j : ℕ) :
    Tendsto (fun x : ℝ => log x ^ j / x ^ (k + 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => log x ^ j / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (pow_nonneg (log_nonneg hx) j) (pow_nonneg (zero_le_one.trans hx) _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_le_div_of_nonneg_left (pow_nonneg (log_nonneg hx) j)
      (zero_lt_one.trans_le hx) (le_self_pow₀ hx (Nat.succ_ne_zero _))

private theorem logWeight_primitive (k j : ℕ) :
    ∃ P : ℝ → ℝ, (∀ x ∈ Ici (1 : ℝ), HasDerivAt P (log x ^ j / x ^ (k + 2)) x) ∧
      Tendsto P atTop (𝓝 0) ∧ P 1 = -(j.factorial : ℝ) / ((k : ℝ) + 1) ^ (j + 1) := by
  induction j with
  | zero =>
    refine ⟨fun x => -(1 / x ^ (k + 1)) / (k + 1 : ℝ), ?_, ?_, by simp⟩
    · intro x hx
      have hp := zero_lt_one.trans_le (mem_Ici.mp hx)
      have h := (((hasDerivAt_const x (1 : ℝ)).fun_div (hasDerivAt_pow (k + 1) x)
        (by positivity)).neg).div_const (k + 1 : ℝ)
      convert h using 1
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_zero,
        pow_succ x (k + 1), pow_succ x k]
      field_simp
      ring
    · simpa using (log_pow_div_tendsto k 0).neg.div_const (k + 1 : ℝ)
  | succ j ih =>
    obtain ⟨P, hd, ht, hv⟩ := ih
    refine ⟨fun x => (((j : ℝ) + 1) * P x - log x ^ (j + 1) / x ^ (k + 1)) / (k + 1 : ℝ),
      ?_, ?_, ?_⟩
    · intro x hx
      have hp := zero_lt_one.trans_le (mem_Ici.mp hx)
      have h := (((hd x hx).const_mul ((j : ℝ) + 1)).sub
        (((Real.hasDerivAt_log hp.ne').fun_pow (j + 1)).fun_div
          (hasDerivAt_pow (k + 1) x) (by positivity))).div_const (k + 1 : ℝ)
      convert h using 1
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        pow_succ (log x) j, pow_succ x (k + 1), pow_succ x k]
      field_simp
      ring
    · simpa using ((ht.const_mul ((j : ℝ) + 1)).sub
        (log_pow_div_tendsto k (j + 1))).div_const (k + 1 : ℝ)
    · simp only [hv, log_one, zero_pow (Nat.succ_ne_zero j), zero_div, sub_zero,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ ((k : ℝ) + 1) (j + 1)]
      field_simp

theorem log_pow_div_integrable (k j : ℕ) :
    IntegrableOn (fun x => log x ^ j / x ^ (k + 2)) (Ioi 1) := by
  obtain ⟨_, hd, ht, _⟩ := logWeight_primitive k j
  refine integrableOn_Ioi_deriv_of_nonneg' hd (fun x hx => ?_) ht
  exact div_nonneg (pow_nonneg (log_nonneg (mem_Ioi.mp hx).le) j)
    (pow_nonneg (zero_le_one.trans (mem_Ioi.mp hx).le) _)

theorem logWeight_integrable (j : ℕ) : IntegrableOn (logWeight j) (Ioi 1) :=
  log_pow_div_integrable 1 j

theorem logWeight_integral (j : ℕ) :
    (∫ x in Ioi (1 : ℝ), logWeight j x) = (j.factorial : ℝ) / 2 ^ (j + 1) := by
  obtain ⟨_, hd, ht, hv⟩ := logWeight_primitive 1 j
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hd (logWeight_integrable j) ht
  rw [hv] at he
  norm_num [logWeight] at he ⊢
  simpa only [neg_div, neg_neg] using he

theorem second_remainder_budget :
    ((∫ x in Ioi (1 : ℝ), logWeight 0 x) +
      2 * (∫ x in Ioi (1 : ℝ), logWeight 1 x) / 3) / 20 = 1 / 30 := by
  norm_num [logWeight_integral, Nat.factorial]

theorem third_remainder_budget :
    ((∫ x in Ioi (1 : ℝ), logWeight 0 x) +
      6 * (∫ x in Ioi (1 : ℝ), logWeight 1 x) +
      11 * (∫ x in Ioi (1 : ℝ), logWeight 2 x) / 2 +
      (∫ x in Ioi (1 : ℝ), logWeight 3 x)) / 20 = 3 / 16 := by
  norm_num [logWeight_integral, Nat.factorial]

end LogMoments

end Gao

