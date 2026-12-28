import QiPolynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The full positive-real-parameter family

For m=2a the change of variables t=s^a removes the integrable endpoint
singularity. Everything is defined on the whole real line.
-/
open Set Real Filter MeasureTheory
open scoped Topology Interval
noncomputable section
namespace QiReal
set_option maxHeartbeats 3200000

def T (m t : ℝ) := |t| ^ (2/m : ℝ)
def w (m x t : ℝ) := 1/(1+x^2*T m t)
def W (m x t : ℝ) := T m t/(1+x^2*T m t)^2
def A (m x : ℝ) := ∫ t in (0:ℝ)..1, w m x t
def N (m x : ℝ) := ∫ t in (0:ℝ)..1, W m x t
def b (x : ℝ) := x^2/(1+x^2)
def U (m x : ℝ) := (1+x^2) * A m x - 1
def L (m x : ℝ) := log (A m x)

variable {m : ℝ}

theorem cT (hm : 0 < m) : Continuous (T m) :=
  continuous_abs.rpow_const fun _ => Or.inr (by positivity)

theorem tnonneg (m t : ℝ) : 0 ≤ T m t := Real.rpow_nonneg (abs_nonneg _) _

theorem tle (hm : 0 < m) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : T m t ≤ 1 :=
  Real.rpow_le_one (abs_nonneg _) (by rw [abs_of_nonneg ht.1]; exact ht.2) (by positivity)

theorem denom (m x t : ℝ) : 0 < 1+x^2*T m t :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (tnonneg _ _))

theorem cw (hm : 0 < m) (x : ℝ) : Continuous (w m x) :=
  continuous_const.div (continuous_const.add (continuous_const.mul (cT hm)))
    (fun _ => (denom _ _ _).ne')

theorem cW (hm : 0 < m) (x : ℝ) : Continuous (W m x) :=
  (cT hm).div ((continuous_const.add (continuous_const.mul (cT hm))).pow 2)
    (fun _ => pow_ne_zero _ (denom _ _ _).ne')

theorem apos (hm : 0 < m) (x : ℝ) : 0 < A m x :=
  intervalIntegral.intervalIntegral_pos_of_pos ((cw hm x).intervalIntegrable _ _)
    (fun _ => one_div_pos.mpr (denom _ _ _)) zero_lt_one

theorem upos (hm : 0 < m) {x : ℝ} (hx : 0 < x) : 0 < U m x := by
  have h : (∫ _t in (0:ℝ)..1, 1/(1+x^2)) < A m x := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one continuousOn_const (cw hm x).continuousOn
    · intro t ht
      apply one_div_le_one_div_of_le (denom m x t)
      exact add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) (tle hm ⟨ht.1.le,ht.2⟩))
    · refine ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
      apply one_div_lt_one_div_of_lt (denom m x 0)
      simp [T, Real.zero_rpow (show (2:ℝ)/m ≠ 0 by positivity), sq_pos_of_pos hx]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h
  unfold U
  rw [div_lt_iff₀ (by positivity)] at h
  linarith

theorem mder (hm : 0 < m) (x : ℝ) : HasDerivAt (A m) (-2*x*N m x) x := by
  have he : -2*x * N m x = ∫ t in (0:ℝ)..1, -2*x*W m x t :=
    (intervalIntegral.integral_const_mul _ _).symm
  rw [he]
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := w m) (F' := fun y t => -2*y*W m y t)
    (μ := volume) (a := 0) (b := 1) (s := {y : ℝ | |y| < |x|+1})
    (bound := fun t => 2*(|x|+1)*T m t)
    (continuous_abs.continuousAt (Iio_mem_nhds (show |x| < |x|+1 by linarith)))
    ?_ ((cw hm x).intervalIntegrable _ _) ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun y => (cw hm y).aestronglyMeasurable
  · exact (continuous_const.mul (cW hm x)).aestronglyMeasurable
  · apply ae_of_all
    intro t _ y hy
    have ht := tnonneg m t
    have hden : 1 ≤ (1+y^2*T m t)^2 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    have hy' : |y| < |x| + 1 := hy
    have hn : 0 ≤ W m y t := by unfold W; positivity
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hy'.le (by norm_num))
      (div_le_self ht hden) hn (by positivity)
  · exact (continuous_const.mul (cT hm)).intervalIntegrable _ _
  · apply ae_of_all
    intro t _ y _
    have h := (((hasDerivAt_id' y).pow 2).mul_const (T m t)).const_add 1
    unfold w W
    convert (hasDerivAt_const y (1:ℝ)).div h (denom m y t).ne' using 1
    simp only [Pi.pow_apply]
    ring

theorem parts (hm : 0 < m) (x : ℝ) :
    A m x - (2*x^2/m)*N m x = 1/(1+x^2) := by
  let f (t : ℝ) := t/(1+x^2*T m t)
  have hc : Continuous f := continuous_id.div
    (continuous_const.add (continuous_const.mul (cT hm))) (fun _ => (denom _ _ _).ne')
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt f (w m x t - (2*x^2/m)*W m x t) t := by
    have hp := ht.1
    have hT : HasDerivAt (T m) ((2/m) * (T m t/t)) t := by
      have hh := Real.hasDerivAt_rpow_const (p := 2/m) (Or.inl hp.ne')
      rw [Real.rpow_sub_one hp.ne'] at hh
      have he : T m t = t^(2/m:ℝ) := by rw [T, abs_of_pos hp]
      rw [he]
      exact hh.congr_of_eventuallyEq ((eventually_mem_set.mpr (Ioi_mem_nhds hp)).mono fun y hy => by
        rw [T, abs_of_pos (show 0 < y from hy)])
    have h := (hT.const_mul (x^2)).const_add 1
    unfold f w W
    convert (hasDerivAt_id' t).div h (denom m x t).ne' using 1
    have hs := denom m x t
    field_simp
  have iw := (cw hm x).intervalIntegrable (μ := volume) 0 1
  have iW := (cW hm x).intervalIntegrable (μ := volume) 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun t => w m x t - (2*x^2/m)*W m x t)
    zero_le_one hc.continuousOn hd (iw.sub (iW.const_mul _))
  rw [intervalIntegral.integral_sub iw (iW.const_mul _), intervalIntegral.integral_const_mul] at h
  simpa [f, A, N, T] using h


theorem original {a : ℝ} (ha : 0 < a) (x : ℝ) :
    A (2*a) x = a * ∫ s in (0:ℝ)..1, s^(a-1)/(1+x^2*s) := by
  let J (y : ℝ) := ∫ t in (0:ℝ)..y, w (2*a) x t
  have hw := cw (show 0 < 2*a by positivity) x
  have hd (y : ℝ) : HasDerivAt J (w (2*a) x y) y :=
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
      hw.aestronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt
  have hc : Continuous J := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  have hp : Continuous (fun t : ℝ => t^a) :=
    continuous_id.rpow_const fun _ => Or.inr ha.le
  have hf (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => J (s^a)) (a*(t^(a-1)/(1+x^2*t))) t := by
    have he : T (2*a) (t^a) = t := by
      rw [T, abs_of_nonneg (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le,
          show a*(2/(2*a))=1 by field_simp, Real.rpow_one]
    convert (hd (t^a)).comp t (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')) using 1
    rw [w, he]
    ring
  have hv : ContinuousOn (fun t : ℝ => 1/(1+x^2*t)) [[(0:ℝ),1]] := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.div (by fun_prop) fun t ht => by have := ht.1; positivity
  have hi : IntervalIntegrable (fun t : ℝ => t^(a-1)/(1+x^2*t)) volume 0 1 := by
    simpa only [← div_eq_mul_one_div] using
      (intervalIntegral.intervalIntegrable_rpow' (show -1 < a-1 by linarith)).mul_continuousOn hv
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun t : ℝ => a*(t^(a-1)/(1+x^2*t))) zero_le_one (hc.comp hp).continuousOn hf
    (hi.const_mul a)
  rw [intervalIntegral.integral_const_mul] at he
  simpa [J, A, Real.zero_rpow ha.ne'] using he.symm

theorem ader (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (A m) (-m*U m x / (x*(1+x^2))) x := by
  convert mder hm x using 1
  unfold U
  have hr := parts hm x
  field_simp at hr
  field_simp
  linear_combination -hr

theorem uder (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (U m) ((2*b x*(1+U m x)-m*U m x)/x) x := by
  convert (((((hasDerivAt_id' x).pow 2).const_add 1).mul (ader hm hx)).sub_const 1) using 1
  simp only [Pi.pow_apply]
  unfold b U
  field_simp
  ring

theorem lder (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (L m) (-m*U m x / (x*(1+U m x))) x := by
  convert (ader hm hx).log (apos hm x).ne' using 1
  have hp := apos hm x
  have hu := upos hm hx
  field_simp
  unfold U
  ring

theorem lder2 (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (L m)) x = (-m/(x^2*(1+U m x)^2)) *
      (2*b x - (m+1-2*b x)*U m x - U m x^2) := by
  let f (y : ℝ) := -m*U m y / (y*(1+U m y))
  have he : deriv (L m) =ᶠ[𝓝 x] f := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (lder hm hy).deriv
  have hu := upos hm hx
  have hd := ((uder hm hx).const_mul (-m)).div
    ((hasDerivAt_id' x).mul ((uder hm hx).const_add 1))
    (show x*(1+U m x) ≠ 0 by positivity)
  rw [he.deriv_eq]
  erw [hd.deriv]
  simp only [Pi.mul_apply]
  field_simp
  ring

end QiReal

