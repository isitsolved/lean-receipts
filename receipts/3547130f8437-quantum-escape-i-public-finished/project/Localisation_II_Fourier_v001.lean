import Localisation_II_CutChecks_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-! The characters are total for every finite Borel measure on the real line. -/

theorem phase_neg (t E : ℝ) : conj (phase t E) = phase (-t) E := by
  simpa [phase] using Scatter.phase_pair 0 t E

theorem phase_add (s t E : ℝ) : phase (s+t) E = phase s E * phase t E := by
  rw [phase,phase,phase,← Complex.exp_add]
  push_cast
  ring_nf

omit [IsFiniteMeasure μ] in
theorem oscill_int {g : ℝ → ℂ} (hg : Integrable g μ) (t : ℝ) :
    Integrable (fun E => phase t E * g E) μ :=
  hg.bdd_mul (c := 1) (phase_cont t).aestronglyMeasurable
    (Eventually.of_forall fun E => (phase_norm t E).le)

theorem weighted_ext (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfi : Integrable f μ) (hgi : Integrable g μ)
    (he : ∀ t, (∫ E, phase t E * f E ∂μ) = ∫ E, phase t E * g E ∂μ) :
    f =ᵐ[μ] g := by
  let w := fun (u : ℝ → ℝ) (x : ℝ) => ENNReal.ofReal (u x)
  have fin (u : ℝ → ℝ) (hi : Integrable u μ) (h : ∀ x, 0 ≤ u x) :
      IsFiniteMeasure (μ.withDensity (w u)) := by
    apply isFiniteMeasure_withDensity
    unfold w
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h)]
    exact ENNReal.ofReal_ne_top
  let := fin f hfi hf0
  let := fin g hgi hg0
  have ch (u : ℝ → ℝ) (hm : Measurable u) (hu : ∀ x, 0 ≤ u x) (t : ℝ) :
      charFun (μ.withDensity (w u)) t = ∫ E, phase (-t) E * u E ∂μ := by
    rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    refine Eventually.of_forall fun E => ?_
    simp [phase, ENNReal.toReal_ofReal (hu E), Complex.real_smul, mul_comm]
  have hm : μ.withDensity (w f) = μ.withDensity (w g) := by
    apply Measure.ext_of_charFun
    funext t
    rw [ch _ hf hf0, ch _ hg hg0, he]
  have heq := (withDensity_eq_iff_of_sigmaFinite hf.ennreal_ofReal.aemeasurable
    hg.ennreal_ofReal.aemeasurable).mp hm
  filter_upwards [heq] with x hx
  simpa only [ENNReal.toReal_ofReal (hf0 x), ENNReal.toReal_ofReal (hg0 x)]
    using congrArg ENNReal.toReal hx

theorem real_part_zero {f : ℝ → ℂ} (hf : Measurable f) (hi : Integrable f μ)
    (he : ∀ t, (∫ E, phase t E * f E ∂μ) = 0) :
    ∀ᵐ E ∂μ, (f E).re = 0 := by
  let g := fun E => (f E).re
  have hg : Measurable g := Complex.continuous_re.measurable.comp hf
  have hg' : Integrable g μ := hi.re
  have h1 (t : ℝ) : (∫ E, phase t E * (g E:ℂ) ∂μ) = 0 := by
    have hh := congrArg (starRingEnd ℂ) (he (-t))
    rw [← integral_conj, map_zero] at hh
    have h := congrArg (fun c : ℂ => c / 2) (congrArg₂ (·+·) (he t) hh)
    have hj : Integrable (fun E => conj (phase (-t) E * f E)) μ := by
      apply (oscill_int hi (-t)).norm.mono'
        (Complex.continuous_conj.comp_aestronglyMeasurable (oscill_int hi (-t)).aestronglyMeasurable)
      filter_upwards with E
      simp
    rw [← integral_add (oscill_int hi t) hj,
      ← integral_div, add_zero, zero_div] at h
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards with E
    rw [map_mul,phase_neg,neg_neg, ← mul_add, Complex.add_conj]
    unfold g
    push_cast
    ring
  have hh := weighted_ext (fun E => |g E| + g E) (fun E => |g E|)
    ((continuous_abs.measurable.comp hg).add hg) (continuous_abs.measurable.comp hg) (fun E => by linarith [neg_le_abs (g E)]) (fun _ => abs_nonneg _)
    (hg'.abs.add hg') hg'.abs (fun t => by
      simp only [Complex.ofReal_add,mul_add]
      rw [integral_add (oscill_int (g := fun E => (↑|g E|:ℂ)) hg'.abs.ofReal t)
        (oscill_int (g := fun E => (↑(g E):ℂ)) hg'.ofReal t), h1, add_zero])
  filter_upwards [hh] with E h
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem fourier_zero {f : ℝ → ℂ} (hf : Measurable f) (hi : Integrable f μ)
    (he : ∀ t, (∫ E, phase t E * f E ∂μ) = 0) : ∀ᵐ E ∂μ, f E = 0 := by
  have hh (t : ℝ) : (∫ E, phase t E * (f E * Complex.I) ∂μ) = 0 := by
    simp only [← mul_assoc,integral_mul_const,he,zero_mul]
  filter_upwards [real_part_zero hf hi he,
    real_part_zero (hf.mul measurable_const) (hi.mul_const _) hh] with x h1 h2
  apply Complex.ext h1
  simpa using h2

end LocalisationII.Orbit
