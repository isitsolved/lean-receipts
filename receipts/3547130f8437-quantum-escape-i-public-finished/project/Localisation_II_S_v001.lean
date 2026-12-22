import Localisation_II_D_v001
import Mathlib.MeasureTheory.Measure.LevyConvergence
open MeasureTheory Filter Set
open scoped Topology Real ENNReal ComplexConjugate InnerProductSpace LinearPMap
noncomputable section
namespace FinishII
open TargetII LocalisationII LocalisationII.Orbit
open LocalisationII.Separation hiding Line

/-- Extract a measure from the limit of transforms. No limiting
probability measure is an input to this result. -/
theorem law_of_limit (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    {f : ℝ → ℂ} (h0 : ContinuousAt f 0)
    (h : ∀ t, Tendsto (fun n => charFun (μ n) t) atTop (𝓝 (f t))) :
    ∃ ν : ProbabilityMeasure ℝ, ∀ t, charFun ν t = f t := by
  have ht := isTightMeasureSet_of_tendsto_charFun h0 h
  let ρ : ℕ → ProbabilityMeasure ℝ := fun n => ⟨μ n,inferInstance⟩
  have e : {x : Measure ℝ | ∃ ν ∈ range ρ, (ν : Measure ℝ) = x} = range μ := by
    ext x
    constructor
    · rintro ⟨_,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨ρ n,mem_range_self n,rfl⟩
  have hc : IsCompact (closure (range ρ)) :=
    isCompact_closure_of_isTightMeasureSet (e.symm ▸ ht)
  obtain ⟨ν,_,φ,hφ,hlim⟩ :=
    hc.tendsto_subseq (x := ρ) (fun n => subset_closure (mem_range_self n))
  refine ⟨ν,fun t => ?_⟩
  exact tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hlim t) ((h t).comp hφ.tendsto_atTop)

/-- Bounded self-adjoint regularisations have scalar laws. Strong orbit
convergence identifies the limit transform, with time reversed for charFun. -/
theorem unit_law {W : ℝ → ℝ} {M : ℝ} (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (z : Line) (hz : ‖z‖ = 1) :
    ∃ ν : ProbabilityMeasure ℝ, Scalar (evolution hm hw) z ν := by
  obtain ⟨A,ha,hA,hu,hgen⟩ := evolution_spec hm hw
  have hf := coupled_lower hm hw hA.action_on
  obtain ⟨B,hb,hc,hl⟩ := regularizers ha ((abs_nonneg _).trans (hw 0)) hf
  obtain ⟨V,hv⟩ := orbit_map ha hb hc hl
  obtain ⟨hd,hg⟩ := group_from_limit ha hb hc hl hv
  have eq := group_unique ha hd hg hu hgen
  subst V
  let μ : ℕ → Measure ℝ := fun n => endpointMeasure (hb n) z
  have hp (n : ℕ) : IsProbabilityMeasure (μ n) :=
    ⟨by simp [μ,Scatter.total,hz]⟩
  let f := fun t : ℝ => ⟪z,evolution hm hw (-t) z⟫_ℂ
  have h0 : Continuous f :=
    continuous_const.inner ((hu.cont z).comp continuous_neg)
  have h (t : ℝ) : Tendsto (fun n => charFun (μ n) t) atTop (𝓝 (f t)) := by
    simp only [μ,Scatter.characteristic]
    exact tendsto_const_nhds.inner (hv (-t) z)
  obtain ⟨ν,hν⟩ := law_of_limit μ h0.continuousAt h
  refine ⟨ν,inferInstance,fun t => ?_⟩
  simpa only [f,charFun_apply_real,neg_neg,Complex.ofReal_mul] using (hν (-t)).symm

/-- S. Push the probability law back to a finite scalar law. The zero
vector has its own measure and no normalisation is used in that case. -/
theorem scalar : AssemblyII.ScalarExistence := by
  intro W M hm hw z
  by_cases hz : z = 0
  · subst z
    exact ⟨0,inferInstance,by simp⟩
  let c : ℂ := ‖z‖
  have hc : c ≠ 0 := by simp [c,hz]
  let w := c⁻¹ • z
  have hw' : ‖w‖ = 1 := norm_smul_inv_norm hz
  have he : c • w = z := smul_inv_smul₀ hc z
  obtain ⟨ν,hν⟩ := unit_law hm hw w hw'
  refine ⟨ENNReal.ofReal (‖z‖^2) • (ν : Measure ℝ),⟨by simp⟩,fun t => ?_⟩
  rw [integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),← hν.2]
  calc
    _ = ⟪c • w,evolution hm hw t (c • w)⟫_ℂ := by rw [he]
    _ = _ := by
      rw [map_smul,inner_smul_left,inner_smul_right,Complex.real_smul]
      simp only [c,Complex.conj_ofReal,Complex.ofReal_mul,sq,mul_assoc]

/-- The closed theorem combines the derivative identification
and the scalar existence theorem. -/
theorem finished : TargetII.TheoremII := AssemblyII.assemble derivative scalar

end FinishII
#print axioms FinishII.scalar
#print axioms FinishII.finished
