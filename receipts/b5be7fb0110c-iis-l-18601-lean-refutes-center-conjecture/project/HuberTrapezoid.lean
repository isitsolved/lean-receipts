import HuberTrapezoidBasic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Huber
open Set MeasureTheory

theorem continuous_affineBetween (a b y₀ y₁ : ℝ) : Continuous (affineBetween a b y₀ y₁) := by
  unfold affineBetween
  fun_prop

theorem isClosed_closedTrapezoid (a b y₀ y₁ z₀ z₁ : ℝ) : IsClosed (closedTrapezoid a b y₀ y₁ z₀ z₁) :=
  (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le ((continuous_affineBetween ..).comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd ((continuous_affineBetween ..).comp continuous_fst)))

private theorem int_affine (a b y₀ y₁ : ℝ) (hab : a < b) :
    (∫ x in a..b, affineBetween a b y₀ y₁ x) = (b-a)*(y₀+y₁)/2 := by
  let c := (y₁-y₀)/(b-a)
  let d := (b*y₀-a*y₁)/(b-a)
  have h : affineBetween a b y₀ y₁ = fun x => c*x+d := by
    funext x
    dsimp [c,d,affineBetween]
    ring
  rw [h, intervalIntegral.integral_add (f:=fun x => c*x) (g:=fun _ => d)
    ((continuous_const.mul continuous_id).intervalIntegrable ..) (continuous_const.intervalIntegrable ..)]
  rw [intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const]
  dsimp [c,d]
  field_simp [ne_of_gt (sub_pos.mpr hab)]
  ring

theorem volume_closedTrapezoid (a b y₀ y₁ z₀ z₁ : ℝ) (hab : a<b) (h₀ : y₀≤z₀) (h₁ : y₁≤z₁) :
    volume (closedTrapezoid a b y₀ y₁ z₀ z₁) = ENNReal.ofReal ((b-a)*((z₀-y₀)+(z₁-y₁))/2) := by
  let f := affineBetween a b y₀ y₁
  let g := affineBetween a b z₀ z₁
  have cf : Continuous f := continuous_affineBetween ..
  have cg : Continuous g := continuous_affineBetween ..
  have lefg : ∀ x∈Icc a b, f x ≤ g x := by
    intro x hx
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hab.le)
    exact add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hx.2))
      (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hx.1))
  have hc := (isClosed_closedTrapezoid a b y₀ y₁ z₀ z₁).measurableSet
  have ho := measurableSet_regionBetween (s:=Icc a b) cf.measurable cg.measurable measurableSet_Icc
  rw [Measure.volume_eq_prod]
  calc
    _ = volume.prod volume (regionBetween f g (Icc a b)) := by
      rw [Measure.prod_apply hc,Measure.prod_apply ho]
      apply lintegral_congr
      intro x
      by_cases hx : x∈Icc a b
      · have hcl : Prod.mk x ⁻¹' closedTrapezoid a b y₀ y₁ z₀ z₁ = Icc (f x) (g x) := by
          ext y; change (x∈Icc a b ∧ _) ↔ _; simp only [hx,true_and]; rfl
        have hop : Prod.mk x ⁻¹' regionBetween f g (Icc a b) = Ioo (f x) (g x) := by
          ext y; change (x∈Icc a b ∧ _) ↔ _; simp [hx]
        rw [hcl,hop,Real.volume_Icc,Real.volume_Ioo]
      · have hcl : Prod.mk x ⁻¹' closedTrapezoid a b y₀ y₁ z₀ z₁ = ∅ := by
          ext y; change (x∈Icc a b ∧ _) ↔ _; simp [hx]
        have hop : Prod.mk x ⁻¹' regionBetween f g (Icc a b) = ∅ := by
          ext y; change (x∈Icc a b ∧ _) ↔ _; simp [hx]
        rw [hcl,hop]
    _ = _ := by
      rw [volume_regionBetween_eq_integral cf.integrableOn_Icc cg.integrableOn_Icc measurableSet_Icc lefg]
      congr 1
      rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hab.le]
      change (∫ x in a..b, g x - f x) = _
      rw [intervalIntegral.integral_sub (cg.intervalIntegrable ..) (cf.intervalIntegrable ..),
          int_affine _ _ _ _ hab,int_affine _ _ _ _ hab]
      ring

#print axioms volume_closedTrapezoid
end Huber
