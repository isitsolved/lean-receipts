import Localisation_II_EnergyIntegral_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M R : ℝ} {z y : Line} {p q : Space}
  {A : Line →ₗ.[ℂ] Line} {U : ℝ → Line →L[ℂ] Line}

variable {B C : Space →ₗ.[ℂ] Space} {V T : ℝ → Space →L[ℂ] Space}

theorem energy_nonneg (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) (z : Line) (p q : Space) :
    0 ≤ energyX W M z p q := by
  rw [← form_integral hm hw,form]
  exact add_nonneg ((sq_nonneg _).trans (side_floor _ _ _)) ((sq_nonneg _).trans (side_floor _ _ _))

theorem growth_real (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A) (hu : Dynamics U) (hg : Generates A U)
    (hz : FormData z p q) (hx : second z ≠ ∞) (t : ℝ) :
    second (U t z) ≠ ∞ ∧
      √(second (U t z)).toReal ≤ √(second z).toReal + 2 * |t| * √(energyX W M z p q) := by
  have h := continuum_upper hm hw ha hA hu hg hz hx t
  refine ⟨ne_of_lt (h.trans_lt ENNReal.ofReal_lt_top),Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

theorem growth_ratio {x a b t : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ |t|)
    (h : √x ≤ a + 2 * |t| * b) :
    x / t^2 ≤ (a + 2*b)^2 := by
  have he : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
  rw [div_le_iff₀ (sq_pos_of_ne_zero (abs_pos.mp he)),← sq_abs t,← mul_pow]
  exact (Real.sqrt_le_iff.mp (h.trans (show a + 2 * |t| * b ≤ (a + 2*b) * |t| by
    nlinarith [mul_le_mul_of_nonneg_left ht ha]))).2

/-- The two-sided late-time bound with the same escape speed at both ends of time. -/
theorem continuum_ratio (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A)
    (hb : IsSelfAdjoint B) (hB : Side W B)
    (hc : IsSelfAdjoint C) (hC : Side (fun x => W (-x)) C)
    (hu : Dynamics U) (gu : Generates A U)
    (hv : Dynamics V) (gv : Generates B V) (ht : Dynamics T) (gt : Generates C T)
    (h : 0 < ‖project U z‖^2) (hz : FormData z p q) (hx : second z ≠ ∞) :
    ∃ v c : ℝ, 0 < v ∧ 0 < c ∧ ∀ᶠ t in atBot ⊔ atTop,
      ‖project U z‖^2 / 2 ≤ outside (v * |t|) (U t z) ∧ second (U t z) ≠ ∞ ∧
      c ≤ (second (U t z)).toReal / t^2 ∧
      (second (U t z)).toReal / t^2 ≤ (√(second z).toReal + 2 * √(energyX W M z p q))^2 := by
  obtain ⟨v,c,hv',hc',he⟩ := ballistic_closure hm hw ha hA hb hB hc hC hu gu hv gv ht gt h
  have hl : Tendsto (fun t : ℝ => |t|) (atBot ⊔ atTop) atTop :=
    tendsto_abs_atBot_atTop.sup tendsto_abs_atTop_atTop
  refine ⟨v,c,hv',hc',?_⟩
  filter_upwards [he,hl.eventually (eventually_ge_atTop 1)] with t hh hlarge
  obtain ⟨hfin,hupp⟩ := growth_real hm hw ha hA hu gu hz hx t
  have hpos : 0 < |t| := lt_of_lt_of_le zero_lt_one hlarge
  refine ⟨hh.1,hfin,?_,growth_ratio (Real.sqrt_nonneg _) hlarge hupp⟩
  rw [le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hpos))]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hh.2

end LocalisationII.Separation

#print axioms LocalisationII.Separation.weak_side
#print axioms LocalisationII.Separation.side_floor
#print axioms LocalisationII.Separation.real_sq
#print axioms LocalisationII.Separation.weak_energy
#print axioms LocalisationII.Separation.cutoff_bound
#print axioms LocalisationII.Separation.slope_bound
#print axioms LocalisationII.Separation.cut_deriv
#print axioms LocalisationII.Separation.cut_first
#print axioms LocalisationII.Separation.pot_comm
#print axioms LocalisationII.Separation.pot_real
#print axioms LocalisationII.Separation.side_flux
#print axioms LocalisationII.Separation.pair_bound
#print axioms LocalisationII.Separation.clipX_ae
#print axioms LocalisationII.Separation.pos_clip
#print axioms LocalisationII.Separation.neg_clip
#print axioms LocalisationII.Separation.action
#print axioms LocalisationII.Separation.flux
#print axioms LocalisationII.Separation.scalar_forget
#print axioms LocalisationII.Separation.flow_graph
#print axioms LocalisationII.Separation.flow_sq
#print axioms LocalisationII.Separation.clip_sq_deriv
#print axioms LocalisationII.Separation.sqrt_growth
#print axioms LocalisationII.Separation.clip_graph
#print axioms LocalisationII.Separation.swap_re
#print axioms LocalisationII.Separation.sq_diff
#print axioms LocalisationII.Separation.side_trial
#print axioms LocalisationII.Separation.trial
#print axioms LocalisationII.Separation.recover_bound
#print axioms LocalisationII.Separation.form_approx
#print axioms LocalisationII.Separation.clip_form
#print axioms LocalisationII.Separation.clip_integral
#print axioms LocalisationII.Separation.clip_le_second
#print axioms LocalisationII.Separation.second_le_of_clip
#print axioms LocalisationII.Separation.moment_form
#print axioms LocalisationII.Separation.mult_form
#print axioms LocalisationII.Separation.form_integral
#print axioms LocalisationII.Separation.continuum_upper
#print axioms LocalisationII.Separation.energy_nonneg
#print axioms LocalisationII.Separation.growth_real
#print axioms LocalisationII.Separation.growth_ratio
#print axioms LocalisationII.Separation.continuum_ratio
