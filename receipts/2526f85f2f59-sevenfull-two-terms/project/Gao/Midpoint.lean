import Gao.Upper
import Gao.Curve
import Gao.Function
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Differentiating the zeta functional equation at one half

The restriction to the real axis is taken only after applying Mathlib's
complex functional equation. The real factor multiplies the real part of ζ,
without assuming that the imaginary part vanishes.
-/

open Real Set Filter
open scoped Topology

noncomputable section
namespace Gao

def riemannReal (s : ℝ) : ℝ := (riemannZeta s).re

private def reflectionFactor (s : ℝ) : ℝ :=
  2 * (2 * π)^(-s) * Real.Gamma s * Real.cos (π * s / 2)

private theorem reflection_real {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    riemannReal (1-s) = reflectionFactor s * riemannReal s := by
  have hne (n : ℕ) : (s : ℂ) ≠ -n := by
    exact_mod_cast (show s ≠ -(n:ℝ) from ((neg_nonpos.mpr n.cast_nonneg).trans_lt hs.1).ne')
  have h : (reflectionFactor s : ℂ) =
      2 * (2 * π : ℂ)^(-(s:ℂ)) * Complex.Gamma (s:ℂ) * Complex.cos (π * (s:ℂ) / 2) := by
    rw [reflectionFactor, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_cos, Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [riemannReal, riemannReal, Complex.ofReal_sub, Complex.ofReal_one,
    riemannZeta_one_sub hne (by exact_mod_cast hs.2.ne), ← h, Complex.ofReal_mul']
  
private theorem reflectionFactor_half : reflectionFactor (1/2) = 1 := by
  have hp : 0 < 2 * π := by positivity
  rw [reflectionFactor, Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
    Real.Gamma_one_half_eq, show π * (1/2) / 2 = π/4 by ring, Real.cos_pi_div_four]
  have hs : 0 < Real.sqrt 2 := by positivity
  have ht : 0 < Real.sqrt π := by positivity
  field_simp

private theorem reflectionFactor_hasDeriv :
    HasDerivAt reflectionFactor
      (-(Real.log (2 * π) + Real.eulerMascheroniConstant + 2 * Real.log 2 + π / 2)) (1/2) := by
  have hpow := HasDerivAt.const_rpow (show 0 < 2 * π by positivity)
    (hasDerivAt_id' (1/2 : ℝ)).neg
  have hcos := (((hasDerivAt_id' (1/2 : ℝ)).const_mul π).div_const 2).cos
  have h := ((hpow.const_mul 2).mul Real.hasDerivAt_Gamma_one_half).mul hcos
  apply h.congr_deriv
  have hv := reflectionFactor_half
  dsimp only [reflectionFactor, Pi.neg_apply, id_eq, Pi.mul_apply] at hv ⊢
  rw [show π * (1 / 2) / 2 = π/4 by ring, Real.cos_pi_div_four,
    Real.Gamma_one_half_eq] at hv
  rw [show π * (1 / 2) / 2 = π/4 by ring, Real.cos_pi_div_four,
    Real.sin_pi_div_four, Real.Gamma_one_half_eq]
  linear_combination
    -(Real.log (2 * π) + Real.eulerMascheroniConstant + 2 * Real.log 2 + π / 2) * hv

theorem riemannReal_hasDeriv_half :
    HasDerivAt riemannReal
      (1/2 * (Real.log (2 * π) + Real.eulerMascheroniConstant + 2 * Real.log 2 + π/2) *
        riemannReal (1/2)) (1/2) := by
  have hd : DifferentiableAt ℝ riemannReal (1/2) :=
    (differentiableAt_riemannZeta
      (show (((1/2 : ℝ) : ℂ)) ≠ 1 by norm_num)).hasDerivAt.real_of_complex.differentiableAt
  have he : (fun s => riemannReal (1-s)) =ᶠ[𝓝 (1/2 : ℝ)]
      (fun s => reflectionFactor s * riemannReal s) := by
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)
      (show (1/2 : ℝ) < 1 by norm_num)] with s hs using reflection_real hs
  have hd' : HasDerivAt riemannReal (deriv riemannReal (1/2)) (1 - 1/2) := by
    rw [show (1:ℝ) - 1/2 = 1/2 by norm_num]
    exact hd.hasDerivAt
  have h := (hd'.comp_const_sub 1 (1/2)).unique
    ((reflectionFactor_hasDeriv.mul hd.hasDerivAt).congr_of_eventuallyEq he)
  rw [reflectionFactor_half] at h
  apply hd.hasDerivAt.congr_deriv
  linarith

theorem riemannReal_deriv_half :
    deriv riemannReal (1/2) = reflectionCoefficient * riemannReal (1/2) :=
  riemannReal_hasDeriv_half.deriv

theorem F_one_midpoint_eval {f : ℝ → ℝ}
    (he : f =ᶠ[𝓝 (1/2 : ℝ)] (fun s => riemannReal s - psi (1-s))) :
    f (1/2) = riemannReal (1/2) + Real.eulerMascheroniConstant + 2 * Real.log 2 ∧
    deriv f (1/2) = reflectionCoefficient * riemannReal (1/2) + π^2 / 2 := by
  have hhalf : (1 : ℝ) - 1/2 = 1/2 := by norm_num
  constructor
  · rw [he.eq_of_nhds]
    rw [hhalf, psi_half]
    ring
  · have hp : HasDerivAt psi (π^2/2) (1 - 1/2) := by
      rw [hhalf, ← deriv_psi_half]
      exact (differentiableAt_psi (by norm_num)).hasDerivAt
    have h := (riemannReal_hasDeriv_half.sub (hp.comp_const_sub 1 (1/2))).congr_of_eventuallyEq he
    rw [h.deriv, sub_neg_eq_add]
    rfl

/-- The only numerical zeta input needed for the two midpoint inequalities
is the short interval for its value, not a bound on its derivative. -/
theorem F_one_midpoint_bounds {f : ℝ → ℝ}
    (he : f =ᶠ[𝓝 (1/2 : ℝ)] (fun s => riemannReal s - psi (1-s)))
    (hz : -1.461 < riemannReal (1/2) ∧ riemannReal (1/2) < -1.460) :
    1/500 < f (1/2) - 1/2 ∧ |deriv f (1/2)-1| < 1/40 := by
  obtain ⟨hv, hd⟩ := F_one_midpoint_eval he
  rw [hv, hd, abs_lt]
  obtain ⟨hl, hu⟩ := reflectionCoefficient_bounds
  have hlo : -2.69 * 1.461 < reflectionCoefficient * riemannReal (1/2) := by
    linarith [mul_lt_mul_of_pos_left hz.1 (show 0 < reflectionCoefficient by linarith)]
  have hhi : reflectionCoefficient * riemannReal (1/2) < -2.68 * 1.460 := by
    linarith [mul_lt_mul_of_pos_left hz.2 (show 0 < reflectionCoefficient by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hz.1, euler_gamma_bounds.1, Real.log_two_gt_d9]
  · linarith only [hlo, pow_lt_pow_left₀ Real.pi_gt_d4 (by norm_num) (by decide : 2 ≠ 0)]
  · linarith only [hhi, pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (by decide : 2 ≠ 0)]

theorem F_one_above_diagonal {f : ℝ → ℝ}
    (he : f =ᶠ[𝓝 (1/2 : ℝ)] (fun s => riemannReal s - psi (1-s)))
    (hz : -1.461 < riemannReal (1/2) ∧ riemannReal (1/2) < -1.460)
    (hf : ∀ x ∈ Icc 0 1, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ Icc 0 1, DifferentiableAt ℝ (deriv f) x)
    (hc : ∀ x ∈ Ioo 0 1, 1/3 ≤ deriv (deriv f) x) :
    ∀ x ∈ Icc 0 1, x < f x := by
  obtain ⟨hv, hd⟩ := F_one_midpoint_bounds he hz
  exact above_diagonal_of_midpoint hf hf' hc hv hd

theorem F_one_above_diagonal_of_zeta
    (hz : (-1.461 : ℝ) < (riemannZeta (1/2)).re ∧ (riemannZeta (1/2)).re < -1.460)
    (hc : ∀ x ∈ Ioo (0 : ℝ) 1, 1/3 ≤ deriv (deriv (F 1)) x) :
    ∀ x ∈ Icc (0 : ℝ) 1, x < F 1 x := by
  apply F_one_above_diagonal _ _
    (fun x hx => (analyticAt_F_unit 1 hx).differentiableAt)
    (fun x hx => (analyticAt_F_unit 1 hx).deriv.differentiableAt) hc
  · filter_upwards [eventually_lt_nhds (show (1/2:ℝ) < 1 by norm_num)] with s hs
    exact F_one_eq hs
  · simpa only [riemannReal, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hz

end Gao
