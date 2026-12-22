import Localisation_II_EndpointNorm_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {W : ℝ → ℝ} {M B R : ℝ}

/-! The input is fixed before the time and window are chosen. -/

def input (g : Lp ℂ 2 μ) (E : ℝ) := (g E)⁻¹

theorem input_mem (g : Lp ℂ 2 μ) : MemLp (input g) 2 (weighted g) := by
  have hm : Measurable (input g) := (Lp.stronglyMeasurable g).measurable.inv
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable,weighted,
    integrable_withDensity_iff (weight_meas g) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply (integrable_const (1:ℝ)).mono' (by
    exact ((hm.norm.pow_const 2).mul (weight_meas g).ennreal_toReal).aestronglyMeasurable)
  filter_upwards with E
  rw [weight,ENNReal.toReal_ofReal (sq_nonneg _),input,norm_inv,inv_pow]
  by_cases h : g E = 0
  · simp [h]
  · rw [inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h)),norm_one]

theorem input_id (W : ℝ → ℝ) (g : Lp ℂ 2 μ) (t x : ℝ) :
    packet W (weighted g) (input g) t x = synth W g (char μ t) x := by
  rw [packet,weighted,integral_withDensity_eq_integral_toReal_smul (weight_meas g)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [char_ae μ t] with E he
  rw [weight,ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, density,
    input,term,coeff,he, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  by_cases hz : g E = 0
  · simp [hz]
  · field_simp

theorem band_packet (hW : Potential W M) (hB : 0 < B) (hb : ∀ᵐ E ∂μ, |E| ≤ B)
    (J : Lp ℂ 2 μ →ₗᵢ[ℂ] Space) {V : ℝ → Space →L[ℂ] Space} (hv : DirichletFlow hW V)
    (hj : ∀ t f, V t (J f) = J (rotate μ t f)) :
    ∃ g : Lp ℂ 2 μ, Bessel (kernel W) (weighted g) ∧ MemLp (input g) 2 (weighted g) ∧
      ∀ (t R : ℝ), 0 ≤ R → ∀ᵐ x ∂volume.restrict (Icc 0 R),
        J (char μ t) x = packet W (weighted g) (input g) t x := by
  obtain ⟨g,hg⟩ := identify hW hB hb J hv hj
  refine ⟨g,weighted_bessel hW hB hb hg,input_mem g,?_⟩
  intro t R hR
  simp_rw [input_id]
  exact hg _ _ hR

theorem band_escape (hW : Potential W M) (hB : 0 < B) (hb : ∀ᵐ E ∂μ, |E| ≤ B)
    (J : Lp ℂ 2 μ →ₗᵢ[ℂ] Space) {V : ℝ → Space →L[ℂ] Space} (hv : DirichletFlow hW V)
    (hj : ∀ t f, V t (J f) = J (rotate μ t f)) (hac : μ ≪ volume)
    {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (hl : Tendsto (fun t => r t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => ∫ x in Icc 0 (r t), ‖J (char μ t) x‖^2) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨g,hg,hi,he⟩ := band_packet hW hB hb J hv hj
  apply (continuum_mass hW hg hB ((weighted_ac g).ae_le hb) ((weighted_ac g).trans hac)
    hi hr hl).congr'
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards [he t (r t) (hr t)] with x hx
  rw [hx]

end LocalisationII.Orbit
