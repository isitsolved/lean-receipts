import Gao.Shape
import Gao.Midpoint
import Gao.ZetaHalf

/-! Certification at q = 1. No input from numerical root finding is used. -/
noncomputable section
open Set Real
namespace Gao

private lemma fourth_half :
    Z 4 (1/2) = -2 + 1/4 + 1/192 + emRemainder 4 (1/2) := by
  have h4 : (1:ℝ) ≤ 4 := by norm_num
  have hsqrt : √(4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Z_eq_emZ h4 (by norm_num), emZ, ← intervalIntegral.integral_of_le h4,
    integral_rpow (Or.inl (by norm_num)), show -(1/2:ℝ)+1 = 1/2 by norm_num,
    Real.one_rpow, Real.rpow_sub_one (by norm_num : (4:ℝ) ≠ 0),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4), ← Real.sqrt_eq_rpow, hsqrt]
  ring

theorem riemann_half_expansion :
    (riemannZeta (1/2)).re =
      1 + 1/√2 + 1/√3 - 4 + 1/4 + 1/192 + emRemainder 4 (1/2) := by
  have h1 := Z_shift (by norm_num : (0:ℝ) < 1) (1/2)
  have h2 := Z_shift (by norm_num : (0:ℝ) < 2) (1/2)
  have h3 := Z_shift (by norm_num : (0:ℝ) < 3) (1/2)
  rw [show (1:ℝ)+1=2 by norm_num, Real.one_rpow,
    Z_eq 1 (by norm_num : (1/2:ℝ) ≠ 1), hurwitz_one] at h1
  push_cast at h1
  rw [show (2:ℝ)+1=3 by norm_num, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← Real.sqrt_eq_rpow, ← one_div] at h2
  rw [show (3:ℝ)+1=4 by norm_num, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3),
    ← Real.sqrt_eq_rpow, ← one_div] at h3
  linarith only [h1, h2, h3, fourth_half]

theorem riemann_half_bounds :
    (-1.461:ℝ) < (riemannZeta (1/2)).re ∧ (riemannZeta (1/2)).re < -1.460 :=
  zeta_half_bounds riemann_half_expansion

theorem F_one_above : ∀ s ∈ Icc (0:ℝ) 1, s < F 1 s := by
  apply F_one_above_diagonal_of_zeta riemann_half_bounds
  intro s hs
  have h0 : 1/3 < deriv (deriv (F 1)) 0 := by
    rw [deriv2_F_zero le_rfl]
    exact emModel_deriv2_one_gt
  exact le_trans h0.le ((second_strictMono zero_lt_one).monotoneOn
    (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hs) hs.1.le)

end Gao
