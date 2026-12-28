import TanPartial
import TanSmooth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Coefficients of the real Taylor series of the squared tangent. -/

noncomputable section
open Real
namespace TanTail

def tcoef (k : ℕ) : ℝ := if k = 0 then 0 else 8/π^2 * a k * (2/π)^(2*k)

private theorem scaled_tan_series :
    Expansion (fun k => (1+delta k)*(2/π)^(2*k+1)) (fun k => 2*k+1) (π/2)
      (fun x => π/4 * Real.tan x) := by
  intro x hx
  have hy : |2 / π * x| < 1 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2/π), div_mul_eq_mul_div]
    exact (div_lt_one Real.pi_pos).mpr (by linarith)
  have h := tan_series (2/π*x) hy
  rw [show π/2 * (2/π*x) = x by field_simp] at h
  refine h.congr_fun fun k => ?_
  change _ = (∑' j, L j ^ (k+1)) * (2/π * x)^(2*k+1)
  rw [(odd_sum k).tsum_eq, mul_pow, mul_assoc]

private theorem sec_sq_series :
    Expansion (fun k => 8/π^2 * a k * (2/π)^(2*k)) (fun k => 2*k) (π/2)
      (fun x => 1 + Real.tan x ^ 2) := by
  intro x hx
  have hd := (Real.hasDerivAt_tan_of_mem_Ioo (x := x) (abs_lt.mp hx)).const_mul (π/4)
  have hh := ((scaled_tan_series.diff x hx).2).mul_left (4/π)
  have hp : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo (abs_lt.mp hx)).ne'
  rw [hd.deriv, show 4/π * (π/4 * (1 / Real.cos x ^ 2)) = 1 + Real.tan x ^ 2 by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq x]] at hh
  refine hh.congr_fun fun k => ?_
  simp only [a, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, pow_succ (2/π) (2*k)]
  field_simp
  ring

/-- The expansion of the squared tangent on its open real disk of convergence. -/
theorem tan_sq_series :
    Expansion tcoef (fun k => 2*k) (π/2) (fun x => Real.tan x ^ 2) := by
  intro x hx
  have h := (sec_sq_series x hx).sub (sec_sq_series 0 (by rw [abs_zero]; positivity))
  simp only [Real.tan_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, add_sub_cancel_left] at h
  refine h.congr_fun fun k => ?_
  by_cases hk : k = 0
  · simp [tcoef, hk]
  · simp [tcoef, hk]

#print axioms tan_sq_series
end TanTail

