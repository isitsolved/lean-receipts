import Localisation_II_HalfLine_v001
import Localisation_II_StateMeasure_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Lattice

/-!
# Individual-time escape for physical absolutely continuous states

The only spectral hypothesis on z concerns the Riesz measure built from
the operator and z. In particular no packet representation of z is assumed.
-/
variable {W : ℕ → ℝ} {K : ℝ}

def acPart (hw : ∀ j, |W j| ≤ K) : Measure ℝ :=
  volume.withDensity ((spectral hw).rnDeriv volume)

theorem acPart_le (hw : ∀ j, |W j| ≤ K) : acPart hw ≤ spectral hw :=
  Measure.withDensity_rnDeriv_le _ _

theorem acPart_ac (hw : ∀ j, |W j| ≤ K) : acPart hw ≪ volume :=
  withDensity_absolutelyContinuous _ _

theorem transform_ac_mem (hw : ∀ j, |W j| ≤ K) (z : Space) :
    MemLp (transform hw z) 2 (acPart hw) :=
  (Lp.memLp _).mono_measure (acPart_le hw)

theorem transform_singular_zero (hw : ∀ j, |W j| ≤ K) (z : Space)
    (hac : stateMeasure hw z ≪ volume) :
    ∀ᵐ E ∂(spectral hw).singularPart volume, transform hw z E = 0 := by
  obtain ⟨S, _, hS, hv⟩ := (spectral hw).mutuallySingular_singularPart volume
  have hm : ∀ᵐ E ∂stateMeasure hw z, E ∈ S := ae_iff.mpr (hac hv)
  rw [state_weight, ae_withDensity_iff (weight_meas hw z)] at hm
  filter_upwards [hm.filter_mono (Measure.absolutelyContinuous_of_le
    ((spectral hw).singularPart_le volume)).ae_le, measure_eq_zero_iff_ae_notMem.mp hS] with E hE hx
  by_contra hn
  apply hx (hE _)
  exact (ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr hn) 2)).ne'

theorem evolution_packet_full (hw : ∀ j, |W j| ≤ K) (z : Space) (t : ℝ) (j : ℕ) :
    (evolution hw t z) j = sitePacket W (spectral hw) (transform hw z) t j := by
  rw [inverse_coordinate hw (evolution hw t z) j, sitePacket]
  apply integral_congr_ae
  filter_upwards [transform_evolution hw z t] with E he
  rw [he, wave]

theorem evolution_packet (hw : ∀ j, |W j| ≤ K) (z : Space)
    (hac : stateMeasure hw z ≪ volume) (t : ℝ) (j : ℕ) :
    (evolution hw t z) j = sitePacket W (acPart hw) (transform hw z) t j := by
  let b : ℝ → ℂ := fun E => Complex.ofReal ((jac W j).eval E)
  let f := wave t (transform hw z) b
  have hi : Integrable f (spectral hw) :=
    wave_integrable (Lp.memLp _) ((spectral_gram hw).mem j) t
  have hz : (∫ E, f E ∂(spectral hw).singularPart volume) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [transform_singular_zero hw z hac] with E he
    simp [f, wave, he]
  rw [evolution_packet_full hw z t j]
  change (∫ E, f E ∂spectral hw) = ∫ E, f E ∂acPart hw
  let : IsFiniteMeasure (spectral hw) := endpoint_finite _ _
  have hd : spectral hw = (spectral hw).singularPart volume + acPart hw :=
    (spectral hw).haveLebesgueDecomposition_add volume
  calc
    _ = ∫ E, f E ∂((spectral hw).singularPart volume + acPart hw) :=
      congrArg (fun μ => ∫ E, f E ∂μ) hd
    _ = _ := by
      rw [integral_add_measure (hi.mono_measure ((spectral hw).singularPart_le volume))
        (hi.mono_measure (acPart_le hw)), hz, zero_add]

/-- One fixed function works simultaneously for every time and site. -/
theorem common_packet (hw : ∀ j, |W j| ≤ K) (z : Space)
    (hac : stateMeasure hw z ≪ volume) :
    ∃ h : ℝ → ℂ, MemLp h 2 (acPart hw) ∧
      ∀ (t : ℝ) (j : ℕ), (evolution hw t z) j = sitePacket W (acPart hw) h t j :=
  ⟨transform hw z, transform_ac_mem hw z, evolution_packet hw z hac⟩

theorem escape (hw : ∀ j, |W j| ≤ K) (z : Space) (hac : stateMeasure hw z ≪ volume)
    {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => ∑ j ∈ Finset.range (⌊R t⌋₊ + 1), ‖(evolution hw t z) j‖^2)
      (cocompact ℝ) (𝓝 0) := by
  obtain ⟨h, hh, he⟩ := common_packet hw z hac
  simp_rw [he]
  exact lattice_mass hw (acPart_le hw) (acPart_ac hw) hh hR hr

end LocalisationII.Lattice
