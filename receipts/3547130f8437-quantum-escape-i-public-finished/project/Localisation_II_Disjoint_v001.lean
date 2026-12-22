import Localisation_II_FullEscape_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {U : ℝ → Line →L[ℂ] Line} {z y : Line}

/-! Orthogonality is deduced from disjoint scalar laws by Fourier uniqueness. -/

theorem cross (hu : Dynamics U) (hz : Law U z μ) (y : Line) :
    ∃ f : ℝ → ℂ, Measurable f ∧ Integrable f μ ∧
      ∀ t, ⟪y,U t z⟫_ℂ = ∫ E, phase t E * conj (f E) ∂μ := by
  obtain ⟨K,hK⟩ := cyclic hu hz
  let g := ContinuousLinearMap.adjoint K.toContinuousLinearMap y
  refine ⟨g,(Lp.stronglyMeasurable g).measurable,(Lp.memLp g).integrable (by norm_num),?_⟩
  intro t
  have he : ⟪y,U t z⟫_ℂ = ⟪g,char μ t⟫_ℂ := by
    rw [← hK]
    exact (ContinuousLinearMap.adjoint_inner_left K.toContinuousLinearMap _ _).symm
  rw [he,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [char_ae μ t] with E hE
  rw [RCLike.inner_apply,hE]

theorem orthogonal_laws (hu : Dynamics U) (hz : Law U z μ) (hy : Law U y ν)
    (hd : μ ⟂ₘ ν) : ⟪y,z⟫_ℂ = 0 := by
  obtain ⟨f,hf,hi,h⟩ := cross hu hz y
  obtain ⟨g,hg,hj,k⟩ := cross hu hy z
  obtain ⟨S,hs,hm,hn⟩ := hd
  classical
  let F := S.piecewise (fun E => -g E) (fun E => conj (f E))
  have h1 : F =ᵐ[μ] (fun E => conj (f E)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hm] with E he
    exact Set.piecewise_eq_of_notMem _ _ _ he
  have h2 : F =ᵐ[ν] (fun E => -g E) := by
    filter_upwards [show ∀ᵐ E ∂ν, E ∈ S from ae_iff.mpr hn] with E he
    exact Set.piecewise_eq_of_mem _ _ _ he
  have hfm : Measurable F := (hg.neg).piecewise hs (Complex.continuous_conj.measurable.comp hf)
  have hfi : Integrable F μ := (hi.norm.mono' hfm.aestronglyMeasurable (by
    filter_upwards [h1] with E he
    simp [he]))
  have hfj : Integrable F ν := hj.neg.congr h2.symm
  have hz' : ∀ᵐ E ∂(μ+ν), F E = 0 := by
    apply fourier_zero hfm (hfi.add_measure hfj)
    intro t
    rw [integral_add_measure (oscill_int hfi t) (oscill_int hfj t)]
    have he : (∫ E, phase t E * F E ∂μ) = ⟪y,U t z⟫_ℂ := by
      rw [h]
      exact integral_congr_ae (h1.mono fun E hE => congrArg (phase t E * ·) hE)
    have hk : (∫ E, phase t E * F E ∂ν) = -⟪y,U t z⟫_ℂ := by
      rw [← hu.isom (-t),← hu.add,neg_add_cancel,hu.start,← inner_conj_symm,k,
        ← integral_conj,← integral_neg]
      apply integral_congr_ae
      filter_upwards [h2] with E hE
      rw [hE,map_mul,phase_neg,neg_neg,starRingEnd_self_apply,mul_neg]
    rw [he,hk,add_neg_cancel]
  have hh := hz'.filter_mono (Measure.absolutelyContinuous_of_le (show μ ≤ μ+ν by
    exact le_add_of_nonneg_right (Measure.zero_le _))).ae_le
  rw [← hu.start z,h]
  exact integral_eq_zero_of_ae (by
    filter_upwards [h1,hh] with E he he'
    simp [← he,he'])

end LocalisationII.Separation
