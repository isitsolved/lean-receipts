import QiArc

open Set Real Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QiArc
set_option maxHeartbeats 3100000

def b (x : ℝ) := x^2/(1+x^2)
def U (n : ℕ) (x : ℝ) := (1+x^2) * A n x - 1
def L (n : ℕ) (x : ℝ) := log (A n x)

theorem unonneg (n : ℕ) (x : ℝ) : 0 ≤ U n x := by
  have hr := mrec n x
  rw [eq_div_iff (by positivity)] at hr
  have hp := mul_nonneg (show 0 ≤ (2*(n:ℝ)+1)*x^2 by positivity)
    (sub_nonneg.mpr (mlt n x).le)
  unfold U A
  linear_combination hp - hr

theorem parts (n : ℕ) (x : ℝ) : (2*(n:ℝ)+1)*M n x - (2*x^2)*N n x = 1/(1+x^2) := by
  let f (t : ℝ) := t^(2*n+1)/(1+x^2*t^2)
  have hd (t : ℝ) : HasDerivAt f ((2*(n:ℝ)+1)*w n x t - (2*x^2)*W n x t) t := by
    have h := (((hasDerivAt_id' t).pow 2).const_mul (x^2)).const_add 1
    unfold f w W
    convert (hasDerivAt_pow (2*n+1) t).div h
      (show 1+x^2*t^2 ≠ 0 by positivity) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      Pi.pow_apply, pow_add]
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun t => (2*(n:ℝ)+1)*w n x t - (2*x^2)*W n x t)
    (fun t _ => hd t) (((iw n x).const_mul _).sub ((iW n x).const_mul _))
  rw [intervalIntegral.integral_sub ((iw n x).const_mul _) ((iW n x).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simpa [f, M, N] using h

theorem ader (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (A n) (-(2*(n:ℝ)+1)*U n x / (x*(1+x^2))) x := by
  convert (mder n x).const_mul (2*(n:ℝ)+1) using 1
  unfold U A
  have hr := parts n x
  rw [eq_div_iff (by positivity)] at hr
  rw [div_eq_iff (by positivity)]
  linear_combination -(2*(n:ℝ)+1) * hr

theorem uder (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (U n) ((2*b x*(1+U n x) - (2*(n:ℝ)+1)*U n x)/x) x := by
  convert (((((hasDerivAt_id' x).pow 2).const_add 1).mul (ader n hx)).sub_const 1) using 1
  simp only [Pi.pow_apply]
  unfold b U
  field_simp
  ring

theorem lder (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (L n) (-(2*(n:ℝ)+1)*U n x / (x*(1+U n x))) x := by
  convert (ader n hx).log (apos n x).ne' using 1
  have hp := apos n x
  have hu := unonneg n x
  field_simp
  unfold U
  ring

theorem lder2 (n : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (L n)) x = (-(2*(n:ℝ)+1)/(x^2*(1+U n x)^2)) *
      (2*b x - (2*(n:ℝ)+1+1-2*b x)*U n x - U n x^2) := by
  let f (y : ℝ) := -(2*(n:ℝ)+1)*U n y / (y*(1+U n y))
  have he : deriv (L n) =ᶠ[𝓝 x] f := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (lder n hy).deriv
  have hu := unonneg n x
  have hd := ((uder n hx).const_mul (-(2*(n:ℝ)+1))).div
    ((hasDerivAt_id' x).mul ((uder n hx).const_add 1))
    (show x*(1+U n x) ≠ 0 by positivity)
  rw [he.deriv_eq]
  erw [hd.deriv]
  simp only [Pi.mul_apply]
  field_simp
  ring

end QiArc

