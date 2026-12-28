import Gao.Remainder
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Midpoint estimate for the Euler–Maclaurin expansion

The tail estimate is for the actual integral. The last theorem uses the
specialization at q = 4 of the Euler–Maclaurin identity.
-/

open Real Set MeasureTheory

noncomputable section
namespace Gao

private theorem tail_integral :
    (∫ x in Ioi (4 : ℝ), x ^ (-(1/2 + 3 : ℝ))) = 1/80 := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  rw [integral_Ioi_rpow_of_lt (by norm_num) h4,
    show -(1/2 + 3 : ℝ) + 1 = -((2 : ℕ) + (1/2 : ℝ)) by norm_num,
    Real.rpow_neg h4.le, Real.rpow_add h4, Real.rpow_natCast, ← Real.sqrt_eq_rpow,
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num

theorem emRemainder_four_half_bound : |emRemainder 4 (1/2)| ≤ 1/5120 := by
  have hb : |∫ x in Ioi (4 : ℝ),
      bernoulliThree (Int.fract (x - 4)) * x ^ (-(1/2 + 3 : ℝ))| ≤ (1/80 : ℝ)/20 := by
    rw [← tail_integral, ← integral_div, ← Real.norm_eq_abs]
    have hi := integrableOn_Ioi_rpow_of_lt
      (show -(1/2 + 3 : ℝ) < -1 by norm_num) (by norm_num : (0 : ℝ) < 4)
    refine norm_integral_le_of_norm_le (Integrable.div_const hi 20) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hp : 0 ≤ x := le_trans (by norm_num : (0 : ℝ) ≤ 4) (mem_Ioi.mp hx).le
    have hr := Real.rpow_nonneg hp (-(1/2 + 3 : ℝ))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_right (bernoulliThree_fract_bound _).le hr).trans_eq
      (by ring)
  rw [emRemainder_def, abs_mul, abs_neg, abs_of_pos (by norm_num :
    (0 : ℝ) < 1 / 2 * (1 / 2 + 1) * (1 / 2 + 2) / 6)]
  linarith only [hb]

private theorem inverse_sqrt_bounds {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 < b)
    (hl : a ^ 2 * x < 1) (hu : 1 < b ^ 2 * x) :
    a < 1 / √x ∧ 1 / √x < b := by
  have h := Real.sqrt_pos.mpr hx
  rw [lt_div_iff₀ h, div_lt_iff₀ h]
  constructor
  · apply (sq_lt_sq₀ (mul_nonneg ha h.le) zero_le_one).mp
    rw [mul_pow, Real.sq_sqrt hx.le, one_pow]
    exact hl
  · apply (sq_lt_sq₀ zero_le_one (mul_nonneg hb.le h.le)).mp
    rw [mul_pow, Real.sq_sqrt hx.le, one_pow]
    exact hu

theorem zeta_half_bounds
    (he : (riemannZeta (1/2)).re =
      1 + 1/√2 + 1/√3 - 4 + 1/4 + 1/192 + emRemainder 4 (1/2)) :
    (-1.461 : ℝ) < (riemannZeta (1/2)).re ∧ (riemannZeta (1/2)).re < -1.460 := by
  have h2 : (0.70710 : ℝ) < 1/√2 ∧ 1/√2 < 0.70711 := by
    apply inverse_sqrt_bounds <;> norm_num
  have h3 : (0.57735 : ℝ) < 1/√3 ∧ 1/√3 < 0.57736 := by
    apply inverse_sqrt_bounds <;> norm_num
  obtain ⟨hlo, hhi⟩ := abs_le.mp emRemainder_four_half_bound
  constructor <;> linarith only [he, h2.1, h2.2, h3.1, h3.2, hlo, hhi]

end Gao
