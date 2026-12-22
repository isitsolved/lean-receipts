import Localisation_II_MomentLimit_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M R : ℝ} {z y : Line} {p q : Space}
  {A : Line →ₗ.[ℂ] Line} {U : ℝ → Line →L[ℂ] Line}

def energyX (W : ℝ → ℝ) (M : ℝ) (z : Line) (p q : Space) : ℝ :=
  ‖p‖^2 + ‖q‖^2 + ∫ x : ℝ, (W x + M) * ‖z x‖^2

theorem mult_form (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) (z : Line) :
    ∃ y : Line, (∀ᵐ x : ℝ, y x = (W x:ℂ) * z x) ∧
      pos y = potential (potentials hm hw).1 (pos z) ∧
      neg y = potential (potentials hm hw).2 (neg z) := by
  have h := mult_ae (μ := volume) (m := fun x => (W x:ℂ)) (C := M)
    (Complex.continuous_ofReal.measurable.comp hm)
    (Eventually.of_forall fun x => by rw [Complex.norm_real,Real.norm_eq_abs]; exact hw x) z
  refine ⟨_,h,?_,?_⟩
  · apply Lp.ext
    filter_upwards [pos_ae _,pos_ae z,potential_ae (potentials hm hw).1 (pos z),
      ae_restrict_of_ae (s := Ici 0) h] with x h1 h2 h3 h4
    rw [h1,h3,h2,h4]
  · apply Lp.ext
    filter_upwards [neg_ae _,neg_ae z,potential_ae (potentials hm hw).2 (neg z),
      ae_restrict_of_ae (s := Ici 0) (neg_ae_pull h)] with x h1 h2 h3 h4
    rw [h1,h3,h2,h4]

theorem form_integral (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) (z : Line) (p q : Space) :
    form hm hw z p q = energyX W M z p q := by
  obtain ⟨y,hy,h1,h2⟩ := mult_form hm hw z
  have he : (∫ x : ℝ, (W x + M) * ‖z x‖^2) = (⟪z,y⟫_ℂ).re + M * ‖z‖^2 := by
    have hi := L2.integrable_inner (𝕜 := ℂ) z y
    have hr := integral_re hi
    have hii := hi.re
    simp only [RCLike.re_to_complex] at hr hii
    rw [L2.inner_def,← hr,norm_square,← integral_const_mul,← integral_add hii
      ((sq_integrable z).const_mul M)]
    apply integral_congr_ae
    filter_upwards [hy] with x hx
    rw [hx,← smul_eq_mul (W x:ℂ),inner_smul_right,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,real_sq,add_mul]
  rw [energyX,he,inner_split,h1,h2,Complex.add_re,norm_split,form,sideEnergy,sideEnergy]
  ring

theorem continuum_upper (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A) (hu : Dynamics U) (hg : Generates A U)
    (hz : FormData z p q) (hx : second z ≠ ∞) (t : ℝ) :
    second (U t z) ≤ ENNReal.ofReal ((√(second z).toReal + 2 * |t| * √(energyX W M z p q))^2) := by
  rw [← form_integral hm hw]
  exact moment_form hm hw ha hA hu hg hz hx t

end LocalisationII.Separation
