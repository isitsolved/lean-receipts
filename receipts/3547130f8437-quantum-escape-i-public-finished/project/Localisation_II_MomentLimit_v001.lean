import Localisation_II_FormRecovery_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M R : ℝ} {z y : Line} {p q : Space}
  {A : Line →ₗ.[ℂ] Line} {U : ℝ → Line →L[ℂ] Line}

theorem clip_integral (hR : 0 ≤ R) (z : Line) :
    ENNReal.ofReal (‖clipX hR z‖^2) =
      ∫⁻ x, ENNReal.ofReal ((min R |x|)^2 * ‖z x‖^2) := by
  rw [norm_square,ofReal_integral_eq_lintegral_ofReal (sq_integrable _)
    (Eventually.of_forall fun _ => sq_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [clipX_ae hR z] with x hx
  rw [hx,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem clip_le_second (hR : 0 ≤ R) (h : second z ≠ ∞) :
    ‖clipX hR z‖ ≤ √(second z).toReal := by
  apply Real.le_sqrt_of_sq_le
  rw [← ENNReal.ofReal_le_iff_le_toReal h,clip_integral,second]
  refine lintegral_mono (fun x => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
  exact (pow_le_pow_left₀ (le_min hR (abs_nonneg x)) (min_le_right R |x|) 2).trans_eq (sq_abs x)

theorem second_le_of_clip {K : ℝ} (hh : ∀ R : ℝ, ∀ hR : 0 ≤ R, ‖clipX hR z‖ ≤ K) :
    second z ≤ ENNReal.ofReal (K^2) := by
  let F : ℕ → ℝ → ℝ≥0∞ := fun n x => ENNReal.ofReal ((min (n:ℝ) |x|)^2 * ‖z x‖^2)
  have hm (n) : Measurable (F n) := by
    have he := (Lp.stronglyMeasurable z).measurable
    unfold F
    fun_prop
  have ht : Monotone F := by
    intro m n h x
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (le_min (Nat.cast_nonneg _) (abs_nonneg x))
        (min_le_min (Nat.cast_le.mpr h) le_rfl) 2) (sq_nonneg _))
  calc
    second z ≤ ∫⁻ x, ⨆ n, F n x := by
      apply lintegral_mono
      intro x
      obtain ⟨n,hn⟩ := exists_nat_gt |x|
      refine le_iSup_of_le n ?_
      dsimp only [F]
      rw [min_eq_right hn.le,sq_abs]
    _ ≤ ENNReal.ofReal (K^2) := by
      rw [lintegral_iSup hm ht]
      apply iSup_le
      intro n
      unfold F
      rw [← clip_integral (Nat.cast_nonneg n)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hh _ _) _)

theorem moment_form (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A) (hu : Dynamics U) (hg : Generates A U)
    (hz : FormData z p q) (hx : second z ≠ ∞) (t : ℝ) :
    second (U t z) ≤ ENNReal.ofReal ((√(second z).toReal + 2 * |t| * √(form hm hw z p q))^2) := by
  apply second_le_of_clip
  intro R hR
  exact (clip_form hm hw ha hA hu hg hz hR t).trans (add_le_add_left (clip_le_second hR hx) _)

end LocalisationII.Separation
