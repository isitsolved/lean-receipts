import Localisation_II_Distribution_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M : ℝ} {A : Line →ₗ.[ℂ] Line} {B C : Space →ₗ.[ℂ] Space}
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {z : Line}
  {U : ℝ → Line →L[ℂ] Line} {V T : ℝ → Space →L[ℂ] Space}
  {l : Filter ℝ}

theorem positive_speed (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A)
    (hb : IsSelfAdjoint B) (hB : Side W B)
    (hc : IsSelfAdjoint C) (hC : Side (fun x => W (-x)) C)
    (hu : Dynamics U) (gu : Generates A U)
    (hv : Dynamics V) (gv : Generates B V) (ht : Dynamics T) (gt : Generates C T)
    (hz : Law U z μ) {b : ℝ} (h : b < ‖project U z‖^2) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ t in atBot ⊔ atTop, b ≤ outside (v * |t|) (U t z) := by
  rw [← cocompact_eq_atBot_atTop]
  apply Lattice.speed_of_windows (F := fun t r => outside r (U t z))
  intro r hr hl
  rw [cocompact_eq_atBot_atTop] at hl ⊢
  have he := mixed_escape hm hw ha hA hb hB hc hC hu gu hv gv ht gt hz hr hl
  exact (eventually_lt_of_lt_liminf (h.trans_le he)
    ⟨0,eventually_map.mpr (Eventually.of_forall fun t => outside_nonneg _ _)⟩).mono
      (fun _ h' => h'.le)

/-- The extended nonnegative integral also covers infinite moments. -/
def second (z : Line) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (x^2 * ‖z x‖^2)

theorem moment_tail {R : ℝ} (hr : 0 ≤ R) (z : Line) :
    ENNReal.ofReal (R^2 * outside R z) ≤ second z := by
  let S := {x : ℝ | R < |x|}
  have hs : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  rw [outside,← integral_const_mul,ofReal_integral_eq_lintegral_ofReal
    ((sq_integrable z).integrableOn.const_mul _) (Eventually.of_forall fun x =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)),← lintegral_indicator hs]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    apply ENNReal.ofReal_le_ofReal
    have h := pow_le_pow_left₀ hr (le_of_lt (show R < |x| from hx)) 2
    rw [sq_abs] at h
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  · rw [indicator_of_notMem hx]
    exact bot_le

theorem ballistic_lower (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A)
    (hb : IsSelfAdjoint B) (hB : Side W B)
    (hc : IsSelfAdjoint C) (hC : Side (fun x => W (-x)) C)
    (hu : Dynamics U) (gu : Generates A U)
    (hv : Dynamics V) (gv : Generates B V) (ht : Dynamics T) (gt : Generates C T)
    (hz : Law U z μ) (h : 0 < ‖project U z‖^2) :
    ∃ v c : ℝ, 0 < v ∧ 0 < c ∧ ∀ᶠ t in atBot ⊔ atTop,
      ‖project U z‖^2 / 2 ≤ outside (v * |t|) (U t z) ∧
      ENNReal.ofReal (c * t^2) ≤ second (U t z) := by
  obtain ⟨v,hv',he⟩ := positive_speed hm hw ha hA hb hB hc hC hu gu hv gv ht gt hz (half_lt_self h)
  refine ⟨v,v^2 * (‖project U z‖^2 / 2),hv',mul_pos (sq_pos_of_pos hv') (half_pos h),?_⟩
  filter_upwards [he] with t hx
  refine ⟨hx, le_trans ?_ (moment_tail (mul_nonneg hv'.le (abs_nonneg t)) (U t z))⟩
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow,sq_abs,mul_right_comm (v^2)]
  exact mul_le_mul_of_nonneg_left hx (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end LocalisationII.Separation
