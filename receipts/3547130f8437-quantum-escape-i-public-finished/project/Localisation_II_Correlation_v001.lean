import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Localisation_II_Flow_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Scatter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}

theorem self_symm (h : IsSelfAdjoint A) (x y : H) :
    ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ := h.isSymmetric x y

theorem real_pair (h : IsSelfAdjoint A) (z : H) (f : ℝ → ℝ) (hf : Continuous f) :
    ⟪z,cfc f A z⟫_ℂ = ((∫ x, f x ∂endpointMeasure h z : ℝ) : ℂ) := by
  rw [vector_integral h z f hf]
  exact (Complex.conj_eq_iff_re.mp ((inner_conj_symm _ _).trans
    (self_symm (cfc_predicate f A) z z))).symm

theorem c_int {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IsSelfAdjoint A) (z : H) {f : ℝ → F} (hf : Continuous f) :
    Integrable f (endpointMeasure h z) := by
  obtain ⟨C, hc⟩ := (spectrum.isCompact ℝ A).exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable ((endpoint_ae h z).mono hc)

theorem pair (h : IsSelfAdjoint A) (z : H) (f : ℝ → ℂ) (hf : Continuous f) :
    ⟪z,cfc (fun x : ℂ => f x.re) A z⟫_ℂ = ∫ x, f x ∂endpointMeasure h z := by
  let r := fun x => (f x).re
  let i := fun x => (f x).im
  have hr : Continuous r := hf.re
  have hi : Continuous i := hf.im
  have he : cfc (fun x : ℂ => f x.re) A = cfc r A + Complex.I • cfc i A := by
    have cr : Continuous (fun x : ℂ => (r x.re : ℂ)) :=
      Complex.continuous_ofReal.comp (hr.comp Complex.continuous_re)
    have ci : Continuous (fun x : ℂ => (i x.re : ℂ)) :=
      Complex.continuous_ofReal.comp (hi.comp Complex.continuous_re)
    rw [cfc_real_eq_complex r h, cfc_real_eq_complex i h, ← cfc_smul Complex.I _ A ci.continuousOn,
      ← cfc_add A _ (fun x : ℂ => Complex.I • (i x.re : ℂ)) cr.continuousOn (ci.const_smul Complex.I).continuousOn]
    apply cfc_congr
    intro x _
    simpa only [r, i, smul_eq_mul, mul_comm Complex.I] using (Complex.re_add_im (f x.re)).symm
  rw [he]
  change ⟪z,cfc r A z + Complex.I • cfc i A z⟫_ℂ = _
  rw [inner_add_right,
    inner_smul_right, real_pair h z r hr, real_pair h z i hi]
  have er : (∫ x, f x ∂endpointMeasure h z).re = ∫ x, r x ∂endpointMeasure h z :=
    (integral_re (c_int h z hf)).symm
  have ei : (∫ x, f x ∂endpointMeasure h z).im = ∫ x, i x ∂endpointMeasure h z :=
    (integral_im (c_int h z hf)).symm
  rw [← er, ← ei, mul_comm Complex.I, Complex.re_add_im]

theorem U_cfc (h : IsSelfAdjoint A) (t : ℝ) :
    U A t = cfc (fun x : ℂ => phase t x.re) A := by
  let c := -Complex.I * (t:ℂ)
  let : IsStarNormal A := h.isStarNormal
  have hc : cfc (fun x : ℂ => c • x) A = c • A := cfc_smul_id c A h.isStarNormal
  rw [U_eq, ← CFC.complex_exp_eq_normedSpace_exp (a := c • A) (IsStarNormal.smul c A),
    ← hc, ← cfc_comp Complex.exp (fun x : ℂ => c • x) A h.isStarNormal
      Complex.continuous_exp.continuousOn (continuous_id.const_smul c).continuousOn]
  apply cfc_congr
  intro x hx
  have hx' : (x.re:ℂ) = x := h.spectrumRestricts.rightInvOn hx
  change Complex.exp (c*x) = Complex.exp _
  unfold c
  congr 1
  push_cast
  rw [hx']
  ring

theorem corr (h : IsSelfAdjoint A) (z : H) (t : ℝ) :
    ⟪z,U A t z⟫_ℂ = ∫ E, phase t E ∂endpointMeasure h z := by
  rw [U_cfc h]
  exact pair h z _ (phase_cont t)

theorem characteristic (h : IsSelfAdjoint A) (z : H) (t : ℝ) :
    charFun (endpointMeasure h z) t = ⟪z,U A (-t) z⟫_ℂ := by
  rw [charFun_apply_real, corr h]
  simp [phase]
end LocalisationII.Scatter
