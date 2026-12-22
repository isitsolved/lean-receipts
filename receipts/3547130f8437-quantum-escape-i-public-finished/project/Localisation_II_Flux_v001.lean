import Localisation_II_HalfClip_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M R : ℝ} {z p y w q : Space} {a b c : ℂ}

theorem pot_real (h : Potential W M) (x : Space) :
    (⟪x,potential h x⟫_ℂ).im = 0 := by
  have he := inner_conj_symm (𝕜 := ℂ) (potential h x) x
  rw [← pot_symm] at he
  have hh := congrArg Complex.im he
  rw [Complex.conj_im] at hh
  linarith

theorem side_flux (h : Potential W M) (hz : WeakSide h z y p a b) (hR : 0 ≤ R) :
    |(⟪potential (cutoff_bound hR) z,potential (cutoff_bound hR) y⟫_ℂ).im| ≤
      2 * ‖potential (cutoff_bound hR) z‖ * ‖p‖ := by
  let k := cutoff_bound hR
  let l := slope_bound R
  have hi := hz.2 _ _ _ (cut_first hR (cut_first hR hz.1))
  change ⟪potential k (potential k z),y⟫_ℂ =
    ⟪potential k (potential k z),potential h z⟫_ℂ +
      ⟪potential l (potential k z) + potential k (potential l z + potential k p),p⟫_ℂ +
      b * conj 0 at hi
  rw [← pot_symm k y,← pot_symm k (potential h z),pot_comm k h,map_add,inner_add_left,inner_add_left,
    pot_comm k l,← pot_symm k p (potential k p),map_zero,mul_zero,add_zero] at hi
  have hp : (⟪potential k p,potential k p⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) _
  have h1 := (Complex.abs_im_le_norm ⟪potential l (potential k z),p⟫_ℂ).trans
    ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (potential_bound l _) (norm_nonneg _)))
  rw [one_mul] at h1
  change |(⟪potential k z,potential k y⟫_ℂ).im| ≤ 2 * ‖potential k z‖ * ‖p‖
  rw [hi,Complex.add_im,Complex.add_im,Complex.add_im,pot_real,hp,add_zero,zero_add,
    ← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by norm_num)

theorem pair_bound {x y a b : ℝ} :
    x*a+y*b ≤ √(x^2+y^2)*√(a^2+b^2) := by
  have ht : (x*a+y*b)^2 ≤ (√(x^2+y^2)*√(a^2+b^2))^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (x*b-y*a)]
  exact le_of_sq_le_sq ht (by positivity)

end LocalisationII.Separation
