module
public import IVFiniteAbel_v001
@[expose] public section
noncomputable section
open MeasureTheory Filter OAI.Anderson
open scoped ENNReal Topology Matrix.Norms.L2Operator Matrix ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace IV.Time.Limit
open Pairs
variable {d m : ℕ}
/-- Normalize a positive mixture of integrations over two compact intervals. -/
theorem mix {a r u v : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : 0 < u*(2*r)+v*(2*(4*r))) {S : Set ℝ} (hw : seg a (4*r) ⊆ S)
    {f : ℝ → ℝ} (hi : IntegrableOn f (seg a r)) (ho : IntegrableOn f (seg a (4*r))) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ S) ∧ Integrable f ν ∧
      (u*(2*r)+v*(2*(4*r))) * (∫ x, f x ∂ν) =
        u*(∫ x in seg a r, f x) + v*(∫ x in seg a (4*r), f x) := by
  let μ := (ENNReal.ofReal u) • volume.restrict (seg a r) +
    (ENNReal.ofReal v) • volume.restrict (seg a (4*r))
  have hμ : μ.real Set.univ = u*(2*r)+v*(2*(4*r)) := by
    unfold μ
    rw [measureReal_add_apply (by simp [seg] <;> finiteness) (by simp [seg] <;> finiteness),
      measureReal_ennreal_smul_apply,measureReal_ennreal_smul_apply,
      measureReal_restrict_apply_univ,measureReal_restrict_apply_univ,
      ENNReal.toReal_ofReal hu,ENNReal.toReal_ofReal hv,width hr,width (by positivity)]
  have h₀ : 0 < (μ Set.univ).toReal := by change 0 < μ.real Set.univ; rw [hμ]; exact hm
  obtain ⟨hz,hf⟩ := ENNReal.toReal_pos_iff.mp h₀
  have hs : ∀ᵐ x ∂μ, x ∈ S := by
    apply ae_add_measure_iff.mpr
    constructor
    · apply Measure.ae_smul_measure
      filter_upwards [ae_restrict_mem (s:=seg a r) measurableSet_Icc] with x hx
      apply hw
      exact seg_mem.mpr ((seg_mem.mp hx).trans (by linarith))
    · apply Measure.ae_smul_measure
      filter_upwards [ae_restrict_mem (s:=seg a (4*r)) measurableSet_Icc] with x hx using hw hx
  have hi' := Integrable.smul_measure hi (show ENNReal.ofReal u ≠ ∞ by finiteness)
  have ho' := Integrable.smul_measure ho (show ENNReal.ofReal v ≠ ∞ by finiteness)
  refine ⟨(μ Set.univ)⁻¹ • μ,⟨?_⟩,Measure.ae_smul_measure hs _,
    (hi'.add_measure ho').smul_measure (ENNReal.inv_ne_top.mpr hz.ne'),?_⟩
  · rw [smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hz.ne' hf.ne]
  rw [← hμ,measureReal_def,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ h₀.ne',one_mul]
  rw [integral_add_measure hi' ho',integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal hu,ENNReal.toReal_ofReal hv,smul_eq_mul,smul_eq_mul]
end IV.Time.Limit
