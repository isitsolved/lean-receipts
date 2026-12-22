import Localisation_II_FullInput_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {W : ℝ → ℝ} {M B R : ℝ}

/-! All-energy physical pairing for one fixed launch, including its phase. -/

variable {J : Lp ℂ 2 μ →ₗᵢ[ℂ] Space} {G : ℝ → ℂ} {v : ℝ → ℂ}

theorem Assembled.on_band (h : Assembled W J G) (hW : Potential W M)
    (n : ℕ) (t : ℝ) (hR : 0 ≤ R) (hv : UnitSegment R v) :
    (∫ x in Icc 0 R, J (put μ (band_meas n) (char (μ.restrict (band n)) t)) x * conj (v x)) =
      ∫ E in band n, wave t G⁻¹ (endpoint (kernel W) R v) E ∂scaled μ G := by
  obtain ⟨g,hg,he⟩ := h.2 n
  refine (pairing hW (by positivity) (band_bound μ n) hg (char _ t) hR hv).trans ?_
  rw [scaled,restrict_withDensity (band_meas n),
    integral_withDensity_eq_integral_toReal_smul (sqWeight_meas h.1)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [char_ae (μ.restrict (band n)) t,slope_ne hg,he] with E h1 h2 h3
  rw [sqWeight,ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,wave,Pi.inv_apply,
    h3,coeff,h1, ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  field_simp

omit [IsFiniteMeasure μ] in
theorem pair_diff (J : Lp ℂ 2 μ →ₗᵢ[ℂ] Space) (a b : Lp ℂ 2 μ) (hv : UnitSegment R v) :
    ‖(∫ x in Icc 0 R, J a x * conj (v x)) - (∫ x in Icc 0 R, J b x * conj (v x))‖ ≤ ‖a-b‖ := by
  have hi (u : Space) : IntegrableOn (fun x => u x * conj (v x)) (Icc 0 R) := by
    apply ((local_mem u R).norm.integrable_mul hv.1.norm).mono'
      ((local_mem u R).aestronglyMeasurable.mul
        (Complex.continuous_conj.comp_aestronglyMeasurable hv.1.aestronglyMeasurable))
    filter_upwards with x
    simp
  have he : (∫ x in Icc 0 R, J a x * conj (v x)) - (∫ x in Icc 0 R, J b x * conj (v x)) =
      ∫ x in Icc 0 R, J (a-b) x * conj (v x) := by
    rw [← integral_sub (hi _) (hi _),map_sub]
    apply integral_congr_ae
    filter_upwards [ae_mono (local_le R) (Lp.coeFn_sub (J a) (J b))] with x hx
    rw [hx,Pi.sub_apply,sub_mul]
  rw [he]
  exact pair_bound J _ hv

theorem Assembled.pair (h : Assembled W J G) (hW : Potential W M)
    (t : ℝ) (hR : 0 ≤ R) (hv : UnitSegment R v) :
    (∫ x in Icc 0 R, J (char μ t) x * conj (v x)) =
      ∫ E, wave t G⁻¹ (endpoint (kernel W) R v) E ∂scaled μ G := by
  have hi := wave_integrable h.input (mem_unit (h.bessel hW R hR v hv)) t
  have ht := tendsto_setIntegral_of_monotone band_meas band_mono (hi.integrableOn)
  rw [band_cover,Measure.restrict_univ] at ht
  refine tendsto_nhds_unique ?_ ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc := (tail_zero (memLp_const (μ := μ) (p := 2) (1:ℂ))).comp
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
  · exact fun _ => norm_nonneg _
  · intro n
    simp only [Function.comp_apply]
    rw [← h.on_band hW n t hR hv,norm_sub_rev]
    refine (pair_diff J _ _ hv).trans ?_
    unfold band
    rw [← Real.sqrt_sq (norm_nonneg _),tail]

end LocalisationII.Orbit
