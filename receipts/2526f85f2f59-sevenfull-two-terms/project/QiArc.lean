import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Integral formulas for the normalized arctangent remainder
-/
open Filter Set Real MeasureTheory
open scoped Topology Interval
noncomputable section
namespace QiArc
set_option maxHeartbeats 2200000

def w (n : ℕ) (x t : ℝ) := t^(2*n) / (1+x^2*t^2)
def M (n : ℕ) (x : ℝ) := ∫ t in (0:ℝ)..1, w n x t
def W (n : ℕ) (x t : ℝ) := t^(2*n+2) / (1+x^2*t^2)^2
def N (n : ℕ) (x : ℝ) := ∫ t in (0:ℝ)..1, W n x t
def A (n : ℕ) (x : ℝ) := (2*(n:ℝ)+1)*M n x

theorem cw (n : ℕ) (x : ℝ) : Continuous (w n x) := by
  unfold w
  exact Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)

theorem cW (n : ℕ) (x : ℝ) : Continuous (W n x) := by
  unfold W
  exact Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)

theorem iw (n : ℕ) (x : ℝ) : IntervalIntegrable (w n x) volume 0 1 :=
  (cw n x).intervalIntegrable _ _

theorem iW (n : ℕ) (x : ℝ) : IntervalIntegrable (W n x) volume 0 1 :=
  (cW n x).intervalIntegrable _ _

theorem mpos (n : ℕ) (x : ℝ) : 0 < M n x := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (iw n x) _ zero_lt_one
  intro t ht
  unfold w
  have := ht.1
  positivity

theorem apos (n : ℕ) (x : ℝ) : 0 < A n x :=
  mul_pos (by positivity) (mpos n x)

theorem imonomial (n : ℕ) :
    (∫ t in (0:ℝ)..1, t^(2*n)) = 1/(2*(n:ℝ)+1) := by
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => u^(2*n+1)/(2*(n:ℝ)+1)) (t^(2*n)) t := by
    convert (hasDerivAt_pow (2*n+1) t).div_const (2*(n:ℝ)+1) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun t : ℝ => t^(2*n)) (a := 0) (b := 1)
    (fun t _ => hd t) ((show Continuous (fun t : ℝ => t^(2*n)) by fun_prop).intervalIntegrable _ _)
  simpa using h

theorem mrec (n : ℕ) (x : ℝ) : M n x + x^2 * M (n+1) x = 1/(2*(n:ℝ)+1) := by
  unfold M
  rw [← imonomial, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (iw n x) ((iw (n+1) x).const_mul _)]
  apply intervalIntegral.integral_congr
  intro t _
  unfold w
  dsimp only
  rw [show 2*(n+1) = 2*n+2 by omega, pow_add]
  field_simp

theorem mlt (n : ℕ) (x : ℝ) : M (n+1) x < M n x := by
  unfold M
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (cw _ _).continuousOn (cw _ _).continuousOn
  · intro t ht
    exact div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one ht.1.le ht.2 (by omega : 2*n ≤ 2*(n+1))) (by positivity)
  · refine ⟨1/2, by norm_num, ?_⟩
    unfold w
    apply div_lt_div_of_pos_right _ (by positivity)
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)


theorem mder (n : ℕ) (x : ℝ) : HasDerivAt (M n) (-2*x * N n x) x := by
  have he : -2*x * N n x = ∫ t in (0:ℝ)..1, -2*x*W n x t :=
    (intervalIntegral.integral_const_mul _ _).symm
  rw [he]
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := w n) (F' := fun y t => -2*y*W n y t)
    (μ := volume) (a := 0) (b := 1) (s := {y : ℝ | |y| < |x|+1})
    (bound := fun t => 2*(|x|+1)*t^(2*n+2))
    (continuous_abs.continuousAt (Iio_mem_nhds (show |x| < |x|+1 by linarith)))
    ?_ (iw n x) ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun y => (cw n y).aestronglyMeasurable
  · exact (continuous_const.mul (cW n x)).aestronglyMeasurable
  · apply ae_of_all
    intro t ht y hy
    rw [uIoc_of_le zero_le_one] at ht
    have ht' := ht.1
    have hden : 1 ≤ (1+y^2*t^2)^2 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    have hy' : |y| < |x| + 1 := hy
    have hn : 0 ≤ W n y t := by unfold W; positivity
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hy'.le (by norm_num))
      (div_le_self (by positivity) hden) hn (by positivity)
  · exact (show Continuous (fun t : ℝ => 2*(|x|+1)*t^(2*n+2)) by fun_prop).intervalIntegrable _ _
  · apply ae_of_all
    intro t _ y _
    have h := (((hasDerivAt_id' y).pow 2).mul_const (t^2)).const_add 1
    unfold w W
    convert (hasDerivAt_const y (t^(2*n))).div h
      (show 1+y^2*t^2 ≠ 0 by positivity) using 1
    simp only [Pi.pow_apply, pow_add]
    ring

theorem arctan_eq (x : ℝ) : x * M 0 x = arctan x := by
  have hd (t : ℝ) : HasDerivAt (fun u => arctan (x*u)) (x*w 0 x t) t := by
    convert ((hasDerivAt_id' t).const_mul x).arctan using 1
    simp [w, mul_pow]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun t => x * w 0 x t) (fun t _ => hd t) ((iw 0 x).const_mul x)
  rw [intervalIntegral.integral_const_mul] at h
  simpa [M] using h

theorem taylor (n : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range n, (-1:ℝ)^i*x^(2*i+1)/(2*(i:ℝ)+1)) +
      (-1:ℝ)^n*x^(2*n+1)*M n x = arctan x := by
  induction n with
  | zero => simpa using arctan_eq x
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ, show 2*(n+1)+1=2*n+1+2 by omega,
        pow_add x (2*n+1) 2]
    linear_combination ih - ((-1:ℝ)^n*x^(2*n+1)) * mrec n x

theorem A_exact (n : ℕ) (x : ℝ) :
    A n x = if x = 0 then 1 else
      (arctan x - ∑ i ∈ Finset.range n, (-1:ℝ)^i*x^(2*i+1)/(2*(i:ℝ)+1)) /
      ((-1:ℝ)^n*x^(2*n+1)/(2*(n:ℝ)+1)) := by
  unfold A
  split_ifs with hx
  · subst x
    have h := mrec n 0
    simp at h
    rw [h]
    field_simp
  · rw [← taylor n x, add_sub_cancel_left]
    field_simp

