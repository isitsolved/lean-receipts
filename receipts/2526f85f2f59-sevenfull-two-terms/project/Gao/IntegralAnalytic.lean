import Gao.Hurwitz
import Gao.Estimates
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Floor

/-! Analytic continuation of both parameter integrals. -/
open Set Filter Topology MeasureTheory Real
noncomputable section
namespace Gao

private def ker (w : ℝ → ℝ) (t : ℝ) (j : ℕ) (s : ℂ) (x : ℝ) : ℂ :=
  (w x : ℂ) * (- (log x : ℂ)) ^ j * zterm x (s + t)

private theorem ker_meas {w : ℝ → ℝ} (hw : Measurable w) (t : ℝ) (j : ℕ) (s : ℂ) :
    Measurable (ker w t j s) := by
  unfold ker zterm
  fun_prop

private theorem ker_le {w : ℝ → ℝ} {x t : ℝ} {s : ℂ} (hx : 1 ≤ x)
    (hw : |w x| ≤ 1) (hs : -1 < s.re) (j : ℕ) :
    ‖ker w t j s x‖ ≤ log x ^ j * x ^ (1 - t) := by
  have hp := zero_lt_one.trans_le hx
  have hl := log_nonneg hx
  have hz : ‖zterm x (s + t)‖ = x ^ (-(s.re + t)) := by
    rw [zterm, Complex.norm_exp, rpow_def_of_pos hp]
    simp [Complex.mul_re, mul_comm]
  rw [ker, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl, hz]
  apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
    (Real.rpow_nonneg hp.le _) (by positivity)
  exact mul_le_of_le_one_left (by positivity) hw

private theorem ker_deriv (w : ℝ → ℝ) (x t : ℝ) (s : ℂ) :
    HasDerivAt (fun z => ker w t 0 z x) (ker w t 1 s x) s := by
  have h := ((((hasDerivAt_id' s).add_const (t : ℂ)).neg.mul_const
    (log x : ℂ)).cexp).const_mul (w x : ℂ)
  simp only [ker, zterm, pow_zero, mul_one, pow_one]
  convert h using 1
  simp only [Pi.neg_apply]
  ring

theorem analyticAt_power_integral {S : Set ℝ} (hm : MeasurableSet S)
    (hS : ∀ x ∈ S, 1 ≤ x) {w : ℝ → ℝ} (hw : Measurable w) (hb : ∀ x, |w x| ≤ 1)
    {t : ℝ} (hi : ∀ j : ℕ, IntegrableOn (fun x => log x ^ j * x ^ (1-t)) S)
    {s : ℝ} (hs : -1 < s) :
    AnalyticAt ℝ (fun u : ℝ => ∫ x in S, w x * x ^ (-(u+t))) s := by
  let g : ℂ → ℂ := fun z => ∫ x in S, ker w t 0 z x
  have hg : AnalyticAt ℂ g s := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (show -1 < (s:ℂ).re from hs))] with z hz
    have hk : IntegrableOn (ker w t 0 z) S := by
      refine (hi 0).mono' (ker_meas hw _ _ _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hm] with x hx using ker_le (hS x hx) (hb x) hz 0
    have hn : {u : ℂ | -1 < u.re} ∈ 𝓝 z :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict S) (F := ker w t 0) (F' := ker w t 1) hn
      (Eventually.of_forall fun u => (ker_meas hw _ _ _).aestronglyMeasurable)
      hk (ker_meas hw _ _ _).aestronglyMeasurable ?_ (hi 1) ?_).2.differentiableAt
    · filter_upwards [ae_restrict_mem hm] with x hx u hu using ker_le (hS x hx) (hb x) hu 1
    · exact Eventually.of_forall fun x u _ => ker_deriv _ _ _ _
  refine hg.re_ofReal.congr (Eventually.of_forall fun u => ?_)
  have he : g u = ((∫ x in S, w x * x ^ (-(u+t)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    simp only [ker, pow_zero, mul_one, ← Complex.ofReal_add,
      zterm_real (zero_lt_one.trans_le (hS x hx)), Complex.ofReal_mul]
  simp only [he, Complex.ofReal_re]

theorem analyticAt_finite_integral (q : ℝ) {s : ℝ} (hs : -1 < s) :
    AnalyticAt ℝ (fun u : ℝ => ∫ x in Ioc 1 q, x ^ (-u)) s := by
  have hi : ∀ j : ℕ, IntegrableOn (fun x => log x ^ j * x ^ (1-(0:ℝ))) (Ioc 1 q) := by
    intro j
    simp only [sub_zero, Real.rpow_one]
    have h : ContinuousOn (fun x => log x ^ j * x) (Icc 1 q) := by
      intro x hx
      exact (((Real.continuousAt_log (zero_lt_one.trans_le hx.1).ne').pow j).mul
        continuousAt_id).continuousWithinAt
    exact (h.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  simpa using analyticAt_power_integral measurableSet_Ioc (fun _ hx => hx.1.le)
    (w := fun _ => 1) measurable_const (fun _ => by norm_num) hi hs

theorem analyticAt_bernoulli_integral {q s : ℝ} (hq : 1 ≤ q) (hs : -1 < s) :
    AnalyticAt ℝ (fun u : ℝ => ∫ x in Ioi q, bernoulliThree (Int.fract (x-q)) *
      x ^ (-(u+3))) s := by
  refine analyticAt_power_integral measurableSet_Ioi (fun x hx => hq.trans (mem_Ioi.mp hx).le)
    (w := fun x => bernoulliThree (Int.fract (x-q))) (by unfold bernoulliThree; fun_prop)
    (fun x => by linarith [bernoulliThree_fract_bound (x-q)]) ?_ hs
  intro j
  have e : 1 - (3:ℝ) = -((2:ℕ) : ℝ) := by norm_num
  simp_rw [e, Real.rpow_neg_natCast, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  exact (log_pow_div_integrable 0 j).mono_set (Ioi_subset_Ioi hq)

end Gao
