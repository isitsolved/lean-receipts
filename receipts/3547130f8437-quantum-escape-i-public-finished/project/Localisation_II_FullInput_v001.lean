import Localisation_II_Assembly_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {W : ℝ → ℝ} {M B R : ℝ}

/-! The global measure is finite on every band. It may have infinite total mass. -/

def sqWeight (G : ℝ → ℂ) (E : ℝ) : ℝ≥0∞ := ENNReal.ofReal (‖G E‖^2)
def scaled (μ : Measure ℝ) (G : ℝ → ℂ) := μ.withDensity (sqWeight G)

variable {J : Lp ℂ 2 μ →ₗᵢ[ℂ] Space} {G : ℝ → ℂ}

theorem sqWeight_meas (h : Measurable G) : Measurable (sqWeight G) :=
  (h.norm.pow_const 2).ennreal_ofReal

theorem Assembled.recover (h : Assembled W J G) :
    (scaled μ G).withDensity (sqWeight G⁻¹) = μ := by
  rw [scaled,← withDensity_mul μ (sqWeight_meas h.1) (sqWeight_meas h.1.inv)]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [h.ne] with E he
  rw [Pi.mul_apply,sqWeight,sqWeight,← ENNReal.ofReal_mul (sq_nonneg _),Pi.inv_apply,
    norm_inv,inv_pow,mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr he)),
    ENNReal.ofReal_one,Pi.one_apply]

theorem Assembled.input (h : Assembled W J G) : MemLp G⁻¹ 2 (scaled μ G) := by
  rw [memLp_two_iff_integrable_sq_norm h.1.inv.aestronglyMeasurable,scaled,
    integrable_withDensity_iff (sqWeight_meas h.1)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (integrable_const (1:ℝ)).congr ?_
  filter_upwards [h.ne] with E he
  rw [sqWeight,ENNReal.toReal_ofReal (sq_nonneg _),Pi.inv_apply,norm_inv,inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr he))]

omit [IsFiniteMeasure μ] in
theorem Assembled.restrict (h : Assembled W J G) (n : ℕ) :
    ∃ g, Represents W (J.comp (put μ (band_meas n))) g ∧
      (scaled μ G).restrict (band n) = weighted g := by
  obtain ⟨g,hg,he⟩ := h.2 n
  refine ⟨g,hg,?_⟩
  rw [scaled,restrict_withDensity (band_meas n),weighted]
  apply withDensity_congr_ae
  filter_upwards [he] with E hE
  rw [sqWeight,weight,hE]

omit [IsFiniteMeasure μ] in
theorem Assembled.finite (h : Assembled W J G) (n : ℕ) :
    IsFiniteMeasure ((scaled μ G).restrict (band n)) := by
  obtain ⟨g,_,he⟩ := h.restrict n
  rw [he]
  infer_instance

theorem Assembled.bessel (h : Assembled W J G) (hW : Potential W M) :
    Bessel (kernel W) (scaled μ G) := by
  intro R hR v hv
  let f := endpoint (kernel W) R v
  have hf : Continuous f := endpoint_continuous hW (kernel_dirichlet hW) hv hR
  apply Lp.eLpNorm_le_of_ae_tendsto (u := (atTop : Filter ℕ))
    (f := fun n => (band n).indicator f) _ _ hf.aestronglyMeasurable
  · apply Eventually.of_forall
    intro E
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ⌈|E|⌉₊] with n hn
    exact (indicator_of_mem (band_mono hn (band_mem E)) f).symm
  · apply Eventually.of_forall
    intro n
    obtain ⟨g,hg,he⟩ := h.restrict n
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (band_meas n).nullMeasurableSet,he]
    exact weighted_bessel hW (by positivity) (band_bound μ n) hg R hR v hv
  · exact fun n => hf.aestronglyMeasurable.indicator (band_meas n)

end LocalisationII.Orbit
