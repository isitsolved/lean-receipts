import Localisation_II_Domain_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {W : ℝ → ℝ} {M B R : ℝ}

/-! No component of the scalar law is lost on dividing by the slope. -/

theorem on_half {p : ℝ → Prop}
    (h : ∀ R : ℝ, 0 ≤ R → ∀ᵐ x ∂volume.restrict (Icc 0 R), p x) :
    ∀ᵐ x ∂dx, p x := by
  have he : Ici (0:ℝ) = ⋃ n : ℕ, Icc 0 (n:ℝ) := by
    ext x
    simp only [mem_Ici,mem_iUnion,mem_Icc]
    exact ⟨fun hx => ⟨⌈x⌉₊,hx,Nat.le_ceil x⟩,fun ⟨_,hx,_⟩ => hx⟩
  rw [dx,he,ae_restrict_iUnion_iff]
  exact fun n => h n (by positivity)

variable {J : Lp ℂ 2 μ →ₗᵢ[ℂ] Space} {g : Lp ℂ 2 μ}

theorem slope_ne (h : Represents W J g) : ∀ᵐ E ∂μ, g E ≠ 0 := by
  let S := {E | g E = 0}
  have hs : MeasurableSet S := (Lp.stronglyMeasurable g).measurable (measurableSet_singleton 0)
  have hm := (memLp_const (μ := μ) (p := 2) (1:ℂ)).indicator hs.nullMeasurableSet
  let f := hm.toLp _
  have hf : ∀ᵐ E ∂μ, f E = S.indicator (fun _ => (1:ℂ)) E := hm.coeFn_toLp
  have hv (x : ℝ) : synth W g f x = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hf] with E he
    rw [term,coeff,he]
    by_cases ht : E ∈ S
    · simp [show g E = 0 from ht]
    · simp [ht]
  have hz : J f = 0 := by
    apply Lp.ext
    filter_upwards [on_half (h f), Lp.coeFn_zero ℂ 2 dx] with x hx hx'
    rw [hx,hv,hx',Pi.zero_apply]
  have h0 := J.injective (hz.trans J.map_zero.symm)
  filter_upwards [hf,Lp.coeFn_zero ℂ 2 μ] with E he he' he0
  rw [h0,he',Pi.zero_apply,indicator_of_mem (show E ∈ S from he0)] at he
  exact zero_ne_one he

theorem recover (h : Represents W J g) :
    (weighted g).withDensity (fun E => ENNReal.ofReal (‖input g E‖^2)) = μ := by
  have hm : Measurable (input g) := (Lp.stronglyMeasurable g).measurable.inv
  rw [weighted, ← withDensity_mul μ (weight_meas g) (hm.norm.pow_const 2).ennreal_ofReal]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [slope_ne h] with E he
  rw [Pi.mul_apply,weight,← ENNReal.ofReal_mul (sq_nonneg _),input,norm_inv,inv_pow,
    mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr he)),ENNReal.ofReal_one,Pi.one_apply]

end LocalisationII.Orbit
