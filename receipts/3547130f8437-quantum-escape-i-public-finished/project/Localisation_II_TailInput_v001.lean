import Localisation_II_LocalEnergy_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {f u v : ℝ → ℂ} {R : ℝ} {a b : ℂ}

theorem decay_one (r : ℝ) :
    IntegrableOn (fun t => Real.exp (r-t)) (Ioi r) ∧
      (∫ t in Ioi r, Real.exp (r-t)) ≤ 1 := by
  have hi (b : ℝ) : IntervalIntegrable (fun t => Real.exp (r-t)) volume r b :=
    (by fun_prop : Continuous (fun t => Real.exp (r-t))).intervalIntegrable _ _
  have hd (x : ℝ) : HasDerivAt (fun y => -Real.exp (r-y)) (Real.exp (r-x)) x := by
    have h := (((hasDerivAt_id' x).const_sub r).exp).neg
    rw [mul_neg_one,neg_neg] at h
    exact h
  have hh (b : ℝ) : (∫ t in r..b, Real.exp (r-t)) ≤ 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hi b),
      sub_self,Real.exp_zero]
    linarith [Real.exp_pos (r-b)]
  have he : IntegrableOn (fun t => Real.exp (r-t)) (Ioi r) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded 1 r (fun b => (hi b).1) tendsto_id
    filter_upwards with b
    simpa only [Real.norm_eq_abs,Real.abs_exp] using hh b
  exact ⟨he,le_of_tendsto (intervalIntegral_tendsto_integral_Ioi _ he tendsto_id)
    (Eventually.of_forall hh)⟩

theorem tail_control (hf : MemLp f 2 dx) (hr : 0 ≤ R) :
    IntegrableOn (fun t => f t * ((Real.exp (R-t)):ℂ)) (Ioi R) ∧
    ‖∫ t in Ioi R, f t * ((Real.exp (R-t)):ℂ)‖ ≤ (∫ t, ‖f t‖^2 ∂dx) + 1 := by
  have hl : volume.restrict (Ioi R) ≤ dx :=
    Measure.restrict_mono_set _ (fun _ hx => hr.trans (le_of_lt hx))
  have h1 := (square_int hf).mono_measure hl
  obtain ⟨h2,h3⟩ := decay_one R
  have h4 : ∀ᵐ t ∂volume.restrict (Ioi R),
      ‖f t * ((Real.exp (R-t)):ℂ)‖ ≤ ‖f t‖^2 + Real.exp (R-t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
    have he := Real.exp_le_one_iff.mpr (sub_nonpos.mpr (mem_Ioi.mp ht).le)
    nlinarith [sq_nonneg (‖f t‖ - Real.exp (R-t)),Real.exp_pos (R-t)]
  have hm : AEStronglyMeasurable (fun t => f t * ((Real.exp (R-t)):ℂ))
      (volume.restrict (Ioi R)) :=
    (hf.mono_measure hl).aestronglyMeasurable.mul
      (by fun_prop : Continuous (fun t => ((Real.exp (R-t)):ℂ))).aestronglyMeasurable
  have hi := (h1.add h2).mono' hm h4
  refine ⟨hi,(norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hi.norm (h1.add h2) h4).trans ?_)⟩
  simp only [Pi.add_apply]
  rw [integral_add h1 h2]
  exact add_le_add (integral_mono_measure hl (Eventually.of_forall fun _ => sq_nonneg _)
    (square_int hf)) h3

end LocalisationII.Separation
