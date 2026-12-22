import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Localisation_II_Dynamics_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Lattice
variable {W : ℕ → ℝ} {K : ℝ}

/-!
# Unitarity and the physical absolutely continuous subspace

The isometry contains all bounded continuous functions in its range. The
absolutely continuous subspace is the inverse image of the functions that
vanish on the singular part of the endpoint measure.
-/

theorem transform_surjective (hw : ∀ j, |W j| ≤ K) :
    Function.Surjective (transform hw) := by
  let : IsFiniteMeasure (spectral hw) := endpoint_finite _ _
  have hd := BoundedContinuousFunction.toLp_denseRange ℂ (spectral hw) ℂ
    (by norm_num : (2:ℝ≥0∞) ≠ ∞)
  intro F
  apply hd.induction_on (p := fun g => g ∈ Set.range (transform hw)) F
    (transform hw).isometry.isClosedEmbedding.isClosed_range
  intro f
  let r := fun E => (f E).re
  let i := fun E => (f E).im
  let a := cfc r (operator hw) (site 0)
  let b := cfc i (operator hw) (site 0)
  refine ⟨a + Complex.I • b, Lp.ext ?_⟩
  have hr := transform_cfc hw (site 0) r (Complex.continuous_re.comp f.continuous)
  have hi := transform_cfc hw (site 0) i (Complex.continuous_im.comp f.continuous)
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (spectral hw) ℂ f,
    transform_add hw a (Complex.I • b), transform_scale hw Complex.I b, hr, hi,
    transform_site_ae hw 0] with E hf h1 h2 h3 h4 h0
  change transform hw a E = _ at h3
  change transform hw b E = _ at h4
  rw [hf, h1, h2, h3, h4, h0, jac, eval_one, Complex.ofReal_one, mul_one, mul_one, mul_comm Complex.I]
  exact Complex.re_add_im _

def spectralEquiv (hw : ∀ j, |W j| ≤ K) : Space ≃ₗᵢ[ℂ] Lp ℂ 2 (spectral hw) :=
  LinearIsometryEquiv.ofSurjective (transform hw) (transform_surjective hw)

theorem ac_iff (hw : ∀ j, |W j| ≤ K) (z : Space) :
    stateMeasure hw z ≪ volume ↔
      ∀ᵐ E ∂(spectral hw).singularPart volume, transform hw z E = 0 := by
  refine ⟨transform_singular_zero hw z, fun hz => ?_⟩
  let : IsFiniteMeasure (spectral hw) := endpoint_finite _ _
  rw [state_weight]
  intro S hS
  rw [withDensity_apply_eq_zero (weight_meas hw z)]
  have hd := (spectral hw).haveLebesgueDecomposition_add volume
  let A := {E : ℝ | weight hw z E ≠ 0} ∩ S
  have h1 : (spectral hw).singularPart volume A = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hz] with E hE
    exact fun h => h.1 (by simp [weight, hE])
  have h2 : acPart hw A = 0 := measure_mono_null inter_subset_right ((acPart_ac hw) hS)
  exact (congrArg (fun μ : Measure ℝ => μ A) hd).trans
    (show (spectral hw).singularPart volume A + acPart hw A = 0 by rw [h1, h2, add_zero])

def acSpace (hw : ∀ j, |W j| ≤ K) : Submodule ℂ Space where
  carrier := {z | ∀ᵐ E ∂(spectral hw).singularPart volume, transform hw z E = 0}
  zero_mem' := by
    change ∀ᵐ E ∂(spectral hw).singularPart volume, transform hw 0 E = 0
    rw [map_zero]
    exact (Lp.coeFn_zero ..).filter_mono
      (Measure.absolutelyContinuous_of_le ((spectral hw).singularPart_le volume)).ae_le
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha, hb, (transform_add hw a b).filter_mono
      (Measure.absolutelyContinuous_of_le ((spectral hw).singularPart_le volume)).ae_le] with E h1 h2 he
    rw [he, h1, h2, add_zero]
  smul_mem' := by
    intro c a ha
    filter_upwards [ha, (transform_scale hw c a).filter_mono
      (Measure.absolutelyContinuous_of_le ((spectral hw).singularPart_le volume)).ae_le] with E h1 he
    rw [he, h1, mul_zero]

theorem mem_acSpace (hw : ∀ j, |W j| ≤ K) (z : Space) :
    z ∈ acSpace hw ↔ stateMeasure hw z ≪ volume := (ac_iff hw z).symm

theorem acSpace_closed (hw : ∀ j, |W j| ≤ K) :
    IsClosed (acSpace hw : Set Space) := by
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hz
  have hl := ((transform hw).continuous.tendsto z).comp ht
  obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  have h0 : ∀ n, ∀ᵐ E ∂(spectral hw).singularPart volume, transform hw (u n) E = 0 := hu
  change ∀ᵐ E ∂(spectral hw).singularPart volume, transform hw z E = 0
  filter_upwards [ae_all_iff.mpr h0, hk.filter_mono
    (Measure.absolutelyContinuous_of_le ((spectral hw).singularPart_le volume)).ae_le] with E he hE
  exact tendsto_nhds_unique hE (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (he (k n)).symm))

instance acComplete (hw : ∀ j, |W j| ≤ K) : CompleteSpace (acSpace hw) :=
  (acSpace_closed hw).completeSpace_coe

def acProjection (hw : ∀ j, |W j| ≤ K) : Space →L[ℂ] Space :=
  (acSpace hw).starProjection

theorem acProjection_ac (hw : ∀ j, |W j| ≤ K) (z : Space) :
    stateMeasure hw (acProjection hw z) ≪ volume :=
  (mem_acSpace hw _).mp ((acSpace hw).starProjection_apply_mem z)

end LocalisationII.Lattice
