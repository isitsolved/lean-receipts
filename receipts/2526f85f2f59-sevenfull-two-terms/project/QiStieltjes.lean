import QiJets
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Convex.Deriv

/-!
# A Stieltjes representation of the arcsine quotient

The change of variables t ↦ t/(a(1−t)+t) supplies the auxiliary probability
measure without trigonometric substitutions. The integrals below are over a
unit square. Clipping the first variable outside the square is used only to
obtain globally continuous integrands.
-/
open Filter Real Set MeasureTheory
open scoped Topology Interval
noncomputable section
namespace QiSine
set_option maxHeartbeats 2800000

def D (t : ℝ) := (1-t)^2 + t^2
def U (s t : ℝ) := (min 1 |s|)^2*t^2/D t

theorem dpos (t : ℝ) : 0 < D t := by
  unfold D
  nlinarith [sq_nonneg (2*t-1)]

theorem cd : Continuous D := by unfold D; fun_prop

theorem cu : Continuous (Function.uncurry U) := by
  unfold U Function.uncurry
  exact Continuous.div (by fun_prop) (cd.comp continuous_snd) (fun p => (dpos _).ne')

theorem urange (s t : ℝ) : U s t ∈ Icc (0:ℝ) 1 := by
  have hd := dpos t
  unfold U
  refine ⟨by positivity, (div_le_one hd).mpr ?_⟩
  have hm := pow_le_pow_left₀ (show 0 ≤ min 1 |s| by positivity) (min_le_left _ _) 2
  have hh := mul_le_mul_of_nonneg_right hm (sq_nonneg t)
  unfold D
  nlinarith [sq_nonneg (1-t)]

def InRange (x : ℝ) : Prop := x^2 < 1

theorem inzero : InRange 0 := by norm_num [InRange]

theorem denom {x : ℝ} (hx : InRange x) (s t : ℝ) : 0 < 1-x^2*U s t := by
  have h := mul_le_mul_of_nonneg_left (urange s t).2 (sq_nonneg x)
  unfold InRange at hx
  linarith

def C₀ := ∫ t in (0:ℝ)..1, 1/D t

theorem cpos : 0 < C₀ := by
  have hc : Continuous (fun t => 1 / D t) := continuous_const.div cd (fun t => (dpos t).ne')
  exact intervalIntegral.intervalIntegral_pos_of_pos
    (hc.intervalIntegrable _ _) (fun t => one_div_pos.mpr (dpos t)) zero_lt_one

theorem transform {a : ℝ} (ha : 0 < a) :
    (∫ u in (0:ℝ)..1, 1 / ((1-u)^2 + a^2 * u^2)) = C₀ / a := by
  let f (t : ℝ) := t/(a*(1-t)+t)
  let f' (t : ℝ) := a/(a*(1-t)+t)^2
  let g (u : ℝ) := 1/((1-u)^2 + a^2*u^2)
  have hp (t : ℝ) (ht : t ∈ [[(0:ℝ),1]]) : 0 < a*(1-t)+t := by
    rw [uIcc_of_le zero_le_one] at ht
    rcases ht.2.eq_or_lt with h | h
    · rw [h]; norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (sub_pos.mpr h)) ht.1
  have hd (t : ℝ) (ht : t ∈ [[(0:ℝ),1]]) : HasDerivAt f (f' t) t := by
    unfold f f'
    have ht' := hp t ht
    convert (hasDerivAt_id' t).div ((((hasDerivAt_id' t).const_sub 1).const_mul a).add
      (hasDerivAt_id' t)) ht'.ne' using 1
    simp only [Pi.add_apply]
    field_simp
    ring
  have hc : ContinuousOn f' [[(0:ℝ),1]] := by
    unfold f'
    exact continuousOn_const.div (by fun_prop) (fun t ht => pow_ne_zero _ (hp t ht).ne')
  have hg (u : ℝ) : 0 < (1-u)^2 + a^2*u^2 := by
    by_cases hu : u = 0
    · simp [hu]
    · positivity
  have hgc : Continuous g :=
    continuous_const.div (by fun_prop) (fun u => (hg u).ne')
  have h := intervalIntegral.integral_comp_mul_deriv hd hc hgc
  rw [show f 0 = 0 by simp [f], show f 1 = 1 by simp [f] ] at h
  change (∫ u in (0:ℝ)..1, g u) = _
  rw [← h, C₀, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t ht
  have hpos := hp t ht
  have hD := dpos t
  simp only [Function.comp_apply, g, f, f']
  have he : (1-t/(a*(1-t)+t))^2+a^2*(t/(a*(1-t)+t))^2 =
      a^2*D t/(a*(1-t)+t)^2 := by
    unfold D
    field_simp
    ring
  rw [he]
  field_simp

theorem inner {x : ℝ} (hx : InRange x) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, (1/D t) * (1/(1-x^2*U s t))) = C₀ / √(1-(x*s)^2) := by
  have h : 0 < 1-(x*s)^2 := by
    rw [mul_pow]
    have h1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hs.1 hs.2 (n := 2)) (sq_nonneg x)
    unfold InRange at hx
    linarith
  rw [← transform (sqrt_pos.mpr h), Real.sq_sqrt h.le]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  have hD := dpos t
  simp only [one_div, ← mul_inv]
  congr 1
  unfold U
  rw [abs_of_nonneg hs.1, min_eq_right hs.2]
  field_simp
  unfold D
  ring

