import Mathlib.Algebra.Polynomial.Sequence
import Localisation_II_Speed_v001
import Localisation_II_Semicircle_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

/-!
# A nonzero test of transport

Determine the free endpoint measure by its monic polynomial moments on a common
compact set. The support of the operator measure need not be known in advance.
-/
namespace LocalisationII.Lattice.Free

theorem compact_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {S : Set ℝ}
    (hs : IsCompact S) (ha : ∀ᵐ E ∂μ, E ∈ S) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨C, hc⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable (ha.mono hc)

theorem moments_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S : Set ℝ} (hs : IsCompact S) (hm : ∀ᵐ E ∂μ, E ∈ S) (hn : ∀ᵐ E ∂ν, E ∈ S)
    (he : ∀ j, (∫ x, (jac V j).eval x ∂μ) = ∫ x, (jac V j).eval x ∂ν)
    (p : ℝ[X]) : (∫ x, p.eval x ∂μ) = ∫ x, p.eval x ∂ν := by
  let J : Polynomial.Sequence ℝ := ⟨jac V, fun i => by
    rw [degree_eq_natDegree (jac_monic_degree V i).1.ne_zero, (jac_monic_degree V i).2]⟩
  have hspan : Submodule.span ℝ (Set.range (jac V)) = ⊤ := J.span (fun i => by
    change IsUnit (jac V i).leadingCoeff
    rw [(jac_monic_degree V i).1.leadingCoeff]
    exact isUnit_one)
  have hp : p ∈ Submodule.span ℝ (Set.range (jac V)) := by
    rw [hspan]
    exact Submodule.mem_top
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨j,rfl⟩ := hq
    exact he j
  | zero => simp
  | add p q _ _ ih ik =>
    simp only [eval_add]
    rw [integral_add (compact_integrable hs hm p.continuous) (compact_integrable hs hm q.continuous),
      integral_add (compact_integrable hs hn p.continuous) (compact_integrable hs hn q.continuous),
      ih, ik]
  | smul a p _ ih => simp only [eval_smul, smul_eq_mul, integral_const_mul, ih]

theorem approx_int {μ : Measure ℝ} [IsFiniteMeasure μ] {S : Set ℝ} [CompactSpace S]
    (ha : ∀ᵐ E ∂μ, E ∈ S) (p : ℕ → ℝ[X]) (f : ℝ → ℝ) (hf : Continuous f)
    (ht : Tendsto (fun n => Polynomial.toContinuousMapOnAlgHom S (p n)) atTop
      (𝓝 (⟨fun x => f x, hf.comp continuous_subtypeVal⟩ : C(S,ℝ)))) :
    Tendsto (fun n => ∫ x, (p n).eval x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let g : C(S,ℝ) := ⟨fun x => f x, hf.comp continuous_subtypeVal⟩
  let P := fun n => Polynomial.toContinuousMapOnAlgHom S (p n)
  have hsup := ht.norm.eventually (gt_mem_nhds (lt_add_one ‖g‖))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖+1) _ _ (integrable_const _) _
  · exact Eventually.of_forall fun n => (p n).continuous.aestronglyMeasurable
  · filter_upwards [hsup] with n hn
    filter_upwards [ha] with E hE
    exact ((P n).norm_coe_le_norm (⟨E,hE⟩ : S)).trans hn.le
  · filter_upwards [ha] with E hE
    exact ((show Continuous (fun F : C(S,ℝ) => F ⟨E,hE⟩) by fun_prop).tendsto g).comp ht

theorem free_measure : spectral bounded = law := by
  let S := spectrum ℝ (operator bounded) ∪ Icc (-2:ℝ) 2
  have hs : IsCompact S := (spectrum.isCompact _ _).union isCompact_Icc
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let : IsFiniteMeasure (spectral bounded) := endpoint_finite _ _
  have hm : ∀ᵐ E ∂spectral bounded, E ∈ S :=
    (endpoint_ae (chain bounded).selfadj (site 0)).mono (fun _ h => Or.inl h)
  have hn : ∀ᵐ E ∂law, E ∈ S := law_ae.mono (fun _ h => Or.inr h)
  have he (j : ℕ) : (∫ x, (jac V j).eval x ∂spectral bounded) = ∫ x, (jac V j).eval x ∂law := by
    have hg := (spectral_gram bounded).gram j 0
    rw [law_jac]
    simpa only [show jac V 0 = 1 from rfl, eval_one, mul_one] using hg
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  obtain ⟨p,hp⟩ := approximate_real S ⟨fun x => f x, f.continuous.comp continuous_subtypeVal⟩
  refine tendsto_nhds_unique (approx_int hm p f f.continuous hp) ?_
  apply (approx_int hn p f f.continuous hp).congr'
  exact Eventually.of_forall fun n => (moments_eq hs hm hn he (p n)).symm

theorem free_ac (z : Space) : stateMeasure bounded z ≪ volume := by
  have h : spectral bounded ≪ volume := by rw [free_measure]; exact law_abs
  rw [state_weight]
  exact (withDensity_absolutelyContinuous _ _).trans h

theorem free_projection (z : Space) : acProjection bounded z = z :=
  Submodule.starProjection_eq_self_iff.mpr ((mem_acSpace bounded z).mpr (free_ac z))

theorem free_nonzero : ‖site 0‖ = 1 ∧ stateMeasure bounded (site 0) ≪ volume :=
  ⟨site_ortho.norm_eq_one _, free_ac _⟩

theorem free_speed :
    ∃ v c : ℝ, 0 < v ∧ 0 < c ∧ ∀ᶠ t in cocompact ℝ,
      1 / 2 ≤ exterior (v * |t|) (evolution bounded t (site 0)) ∧
      ENNReal.ofReal (c * t^2) ≤ secondMoment (evolution bounded t (site 0)) := by
  have h : ‖acProjection bounded (site 0)‖^2 = 1 := by
    rw [free_projection, free_nonzero.1, one_pow]
  simpa only [h] using ballistic_lower bounded (site 0) (by rw [h]; exact zero_lt_one)

end LocalisationII.Lattice.Free
