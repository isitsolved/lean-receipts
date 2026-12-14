import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Basic

/-! §9, equation (21). The logarithmic mean extends continuously at a
coincident pair and at the zero endpoint. -/
noncomputable section
open Real Filter Topology MeasureTheory
namespace Trinomial.LogMultiplier

def mean (v u : ℝ) := ∫ y : ℝ in 0..1, v^(1-y)*u^y

lemma mean_exp {v u : ℝ} (hv : 0 < v) (hu : 0 < u) :
    mean v u = ∫ y : ℝ in 0..1, exp ((log u-log v)*y+log v) := by
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [rpow_def_of_pos hv,rpow_def_of_pos hu,← exp_add]
  congr 1
  ring

theorem mean_eq {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (hne : u ≠ v) :
    mean v u = (u-v)/(log u-log v) := by
  have hl : log u-log v ≠ 0 := sub_ne_zero.mpr (fun h =>
    hne (log_injOn_pos hu hv h))
  rw [mean_exp hv hu,intervalIntegral.integral_comp_mul_add exp hl,integral_exp,
      mul_zero,zero_add,mul_one,sub_add_cancel,exp_log hv,exp_log hu,smul_eq_mul]
  ring

theorem mean_diag {v : ℝ} (hv : 0 < v) : mean v v = v := by
  rw [mean_exp hv hv]
  simp [exp_log hv]

theorem mean_zero (v : ℝ) : mean v 0 = 0 := by
  trans ∫ _y : ℝ in 0..1, (0:ℝ)
  · apply intervalIntegral.integral_congr_ae
    filter_upwards with y hy
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hy
    rw [Real.zero_rpow hy.1.ne',mul_zero]
  · simp

theorem mean_identity {v u : ℝ} (hv : 0 < v) (hu : 0 < u) :
    (log u-log v)*mean v u = u-v := by
  by_cases h : u = v
  · subst u;ring
  · rw [mean_eq hv hu h,mul_div_cancel₀ _ (sub_ne_zero.mpr (fun he => h (log_injOn_pos hu hv he)))]

theorem mean_continuous {v : ℝ} (hv : 0 < v) : ContinuousOn (mean v) (Set.Ici 0) := by
  intro u hu
  rcases eq_or_lt_of_le (show 0 ≤ u from hu) with rfl|hu
  · refine continuousWithinAt_Ioi_iff_Ici.mp ?_
    rw [ContinuousWithinAt,mean_zero]
    have ht : Tendsto (fun t => log t-log v) (𝓝[>] 0) atBot := by
      apply tendsto_atBot.2
      intro b
      filter_upwards [tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (b+log v))]
        with x hx using by linarith
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hd := hi.sub_const v
    apply (hd.div_atBot ht).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hv)]
      with x hx hx'
    exact (mean_eq hv hx (show x < v from hx').ne).symm
  · have hc : Continuous (fun w : ℝ =>
        ∫ y : ℝ in 0..1, exp ((w-log v)*y+log v)) := by
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f:=fun w y => exp ((w-log v)*y+log v)) (by unfold Function.uncurry;fun_prop)
        (continuous_const (y:=(1:ℝ)))
    apply ContinuousAt.continuousWithinAt
    apply (hc.continuousAt.comp (continuousAt_log hu.ne')).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hu] with t ht
    exact mean_exp hv ht

def rad (l : ℝ) := exp (-2*l)
def distSq (z : ℂ) : ℝ := ‖1-z‖^2
def symbol (z : ℂ) := -log ‖1-z‖
def poly (l : ℝ) (H : ℕ) (z : ℂ) :=
  (z-1)^H*(z^2 - (2-(rad l:ℂ))*z + 1)/(1+(rad l:ℂ))
def mult (l : ℝ) (H : ℕ) (z : ℂ) :=
  2*z*(z-1)^H*((1+(↑|l|:ℂ))/(1+(rad l:ℂ)))*(mean (rad l) (distSq z):ℂ)

theorem continuous_mult (l : ℝ) (H : ℕ) : Continuous (mult l H) := by
  have hc : Continuous (fun z => mean (rad l) (distSq z)) :=
    (mean_continuous (exp_pos (-2*l))).comp_continuous
      (f:=distSq) (by unfold distSq;fun_prop) (fun z => show 0 ≤ ‖1-z‖^2 from sq_nonneg _)
  unfold mult
  fun_prop

theorem at_one (l : ℝ) (H : ℕ) : mult l H 1 = 0 := by
  simp [mult,distSq,mean_zero]

theorem at_equal (l : ℝ) (H : ℕ) (z : ℂ) (h : distSq z = rad l) :
    mult l H z = 2*z*(z-1)^H*((1+(↑|l|:ℂ))/(1+(rad l:ℂ)))*(rad l:ℂ) := by
  rw [mult,h,mean_diag (v:=rad l) (exp_pos _)]

lemma quadratic (l : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    z^2 - (2-(rad l:ℂ))*z + 1 = z*((rad l:ℂ)-distSq z) := by
  have h := Complex.mul_conj z
  rw [Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one] at h
  rw [distSq,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sub,map_one]
  linear_combination (z-1)*h

lemma divided (l : ℝ) (z : ℂ) (hne : z ≠ 1) :
    2*(symbol z-l)*mean (rad l) (distSq z) = rad l - distSq z := by
  have hu : 0 < distSq z := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))) _
  have e := mean_identity (exp_pos (-2*l)) hu
  rw [log_exp,distSq,log_pow] at e
  norm_num only [Nat.cast_ofNat] at e
  unfold symbol distSq rad
  linear_combination -e

/-- The multiplier identity even at the zeros of the denominator.
At z=1, the logarithm is totalized and both sides vanish for H>0. -/
theorem multiply (l : ℝ) {H : ℕ} (hH : 0 < H) (z : ℂ) (hz : ‖z‖ = 1) :
    mult l H z * ((symbol z:ℂ)-l) = (1+(↑|l|:ℂ))*poly l H z := by
  by_cases he : z = 1
  · subst z;simp [at_one,poly,zero_pow hH.ne']
  have hd : 2*((symbol z:ℂ)-l)*(mean (rad l) (distSq z):ℂ) =
      (rad l:ℂ)-distSq z := by exact_mod_cast divided l z he
  rw [mult,poly,quadratic l z hz,← hd]
  ring

theorem formula21 (l : ℝ) {H : ℕ} (hH : 0 < H) (z : ℂ) (hz : ‖z‖ = 1)
    (hne : symbol z ≠ l) :
    mult l H z = (1+(↑|l|:ℂ))*poly l H z / ((symbol z:ℂ)-l) := by
  exact (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast hne))).mpr (multiply l hH z hz)

/-- At the double root (v = 4), the continuous multiplier has a
finite value given by the diagonal of the logarithmic mean. -/
theorem double_root (l : ℝ) (h : rad l = 4) (H : ℕ) :
    (∀ z : ℂ, z^2 - (2-(rad l:ℂ))*z + 1 = (z+1)^2) ∧
    mult l H (-1) = 2*(-1)*(-1-1)^H*((1+(↑|l|:ℂ))/(1+(rad l:ℂ)))*(4:ℂ) := by
  constructor
  · intro z;rw [h];push_cast;ring
  · have he : distSq (-1) = rad l := by
      rw [distSq,h,show (1:ℂ)- -1 = 2 by ring]
      norm_num
    rw [at_equal _ _ _ he,h];norm_num

#print axioms continuous_mult
#print axioms multiply
#print axioms formula21
#print axioms double_root
end Trinomial.LogMultiplier
