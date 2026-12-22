import Localisation_II_Evolution_v001
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Lattice

/-!
# Identification of the spectral measure of every physical state

Approximate continuous functions uniformly on the real spectrum. This gives
the intertwining identity for the continuous functional calculus. Uniqueness
of finite measures from their bounded continuous tests then identifies the
scalar spectral measure, with the normalization fixed by the actual state.
-/

variable {W : ℕ → ℝ} {K : ℝ}

theorem transform_polynomial (hw : ∀ j, |W j| ≤ K) (z : Space) (p : ℝ[X]) :
    ∀ᵐ E ∂spectral hw, transform hw (aeval (operator hw) p z) E =
      (Complex.ofReal (p.eval E)) * transform hw z E := by
  induction p using Polynomial.induction_on' with
  | add p q ih ik =>
    rw [map_add]
    filter_upwards [transform_add hw (aeval (operator hw) p z) (aeval (operator hw) q z),
      ih, ik] with E ha hb hc
    refine ha.trans ?_
    rw [hb, hc, eval_add, Complex.ofReal_add, add_mul]
  | monomial n a =>
    rw [aeval_monomial]
    let w := (operator hw ^ n) z
    have hpow : ∀ᵐ E ∂spectral hw, transform hw w E = (E:ℂ)^n * transform hw z E := by
      simpa only [one_smul, one_mul] using transform_power hw 1 z n
    change ∀ᵐ E ∂spectral hw, transform hw ((algebraMap ℝ (Space →L[ℂ] Space) a) w) E = _
    rw [ContinuousLinearMap.algebraMap_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    filter_upwards [transform_scale hw (a:ℂ) w, hpow] with E h1 h2
    refine h1.trans ?_
    rw [h2, eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]

theorem approximate_real (S : Set ℝ) [CompactSpace S] (f : C(S, ℝ)) :
    ∃ p : ℕ → ℝ[X], Tendsto (fun n => Polynomial.toContinuousMapOnAlgHom S (p n)) atTop (𝓝 f) := by
  have hf : f ∈ closure (polynomialFunctions S : Set C(S, ℝ)) := by
    change f ∈ (polynomialFunctions S).topologicalClosure
    rw [polynomialFunctions.topologicalClosure]
    exact Algebra.mem_top
  rw [polynomialFunctions_coe] at hf
  obtain ⟨g, hg, ht⟩ := mem_closure_iff_seq_limit.mp hf
  choose p hp using hg
  exact ⟨p, by simp_rw [hp]; exact ht⟩

theorem transform_cfc (hw : ∀ j, |W j| ≤ K) (z : Space) (f : ℝ → ℝ) (hf : Continuous f) :
    ∀ᵐ E ∂spectral hw, transform hw (cfc f (operator hw) z) E =
      Complex.ofReal (f E) * transform hw z E := by
  let S := spectrum ℝ (operator hw)
  let g : C(S, ℝ) := ⟨fun x => f x, hf.comp continuous_subtypeVal⟩
  obtain ⟨p, hp⟩ := approximate_real S g
  have ha := (chain hw).selfadj
  have hc : Tendsto (fun n => aeval (operator hw) (p n)) atTop (𝓝 (cfc f (operator hw))) := by
    have hh := ((cfcHom_continuous (R := ℝ) ha).tendsto g).comp hp
    have he (n : ℕ) : aeval (operator hw) (p n) =
        cfcHom (R := ℝ) ha (Polynomial.toContinuousMapOnAlgHom S (p n)) := by
      rw [← cfc_polynomial (p n) (operator hw) ha,
        cfc_apply _ _ ha (p n).continuous.continuousOn]
      rfl
    simp_rw [he]
    rw [cfc_apply f _ ha hf.continuousOn]
    exact hh
  have happ : Continuous (fun T : Space →L[ℂ] Space => T z) := continuous_id.clm_apply continuous_const
  apply ae_limit (u := fun n E => Complex.ofReal ((p n).eval E) * transform hw z E)
    (((transform hw).continuous.tendsto _).comp ((happ.tendsto _).comp hc))
    (fun n => transform_polynomial hw z (p n))
  filter_upwards [endpoint_ae ha (site 0)] with E hE
  have he : Tendsto (fun n => (p n).eval E) atTop (𝓝 (f E)) :=
    ((show Continuous (fun F : C(S, ℝ) => F ⟨E,hE⟩) by fun_prop).tendsto g).comp hp
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp he).mul_const _

/-- The positive functional for the state itself, with no appeal to its transform. -/
def stateMeasure (hw : ∀ j, |W j| ≤ K) (z : Space) : Measure ℝ :=
  endpointMeasure (chain hw).selfadj z

instance state_finite (hw : ∀ j, |W j| ≤ K) (z : Space) :
    IsFiniteMeasure (stateMeasure hw z) := endpoint_finite _ _

def weight (hw : ∀ j, |W j| ≤ K) (z : Space) (E : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖transform hw z E‖^2)

theorem weight_meas (hw : ∀ j, |W j| ≤ K) (z : Space) :
    Measurable (weight hw z) :=
  ((Lp.stronglyMeasurable (transform hw z)).measurable.norm.pow_const 2).ennreal_ofReal

theorem state_weight (hw : ∀ j, |W j| ≤ K) (z : Space) :
    stateMeasure hw z = (spectral hw).withDensity (weight hw z) := by
  have hi := square_int (Lp.memLp (transform hw z))
  have hfinite : (∫⁻ E, weight hw z E ∂spectral hw) ≠ ∞ := by
    have he := ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (fun E => sq_nonneg _))
    unfold weight
    rw [← he]
    exact ENNReal.ofReal_ne_top
  let : IsFiniteMeasure ((spectral hw).withDensity (weight hw z)) :=
    isFiniteMeasure_withDensity hfinite
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let y := cfc (fun x => f x) (operator hw) z
  have he := transform_cfc hw z f f.continuous
  rw [stateMeasure, vector_integral (chain hw).selfadj z f f.continuous,
    ← (transform hw).inner_map_map, L2.inner_def,
    integral_withDensity_eq_integral_toReal_smul (weight_meas hw z)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  change RCLike.re (∫ x, inner ℂ (transform hw z x) (transform hw y x) ∂spectral hw) = _
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) (transform hw z) (transform hw y))]
  apply integral_congr_ae
  filter_upwards [he] with E hE
  change transform hw y E = _ at hE
  rw [hE, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, weight, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]
  rfl

end LocalisationII.Lattice
