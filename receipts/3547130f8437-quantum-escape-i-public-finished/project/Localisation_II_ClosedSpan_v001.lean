import Localisation_II_CutAudit_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M : ℝ} {A : Line →ₗ.[ℂ] Line} {B C : Space →ₗ.[ℂ] Space}
variable {z : Line}
  {U : ℝ → Line →L[ℂ] Line} {V T : ℝ → Space →L[ℂ] Space}
  {l : Filter ℝ}

/-! Extend the proved convergence from individual absolutely continuous
laws to the closed subspace. The transport conclusions then apply to every
state, given just the self-adjoint systems and compatible dynamics. -/

theorem inside_add (R : ℝ) (u v : Line) :
    inside R (u + v) = inside R u + inside R v := by
  apply Lp.ext
  filter_upwards [inside_ae R (u+v),inside_ae R u,inside_ae R v,
    Lp.coeFn_add u v,Lp.coeFn_add (inside R u) (inside R v)] with x h1 h2 h3 h4 h5
  rw [h1,h5,Pi.add_apply,h2,h3]
  by_cases h : x ∈ Icc (-R) R
  · rw [indicator_of_mem h,indicator_of_mem h,indicator_of_mem h,h4,Pi.add_apply]
  · simp [h]

theorem inside_smul (R : ℝ) (a : ℂ) (u : Line) :
    inside R (a • u) = a • inside R u := by
  apply Lp.ext
  filter_upwards [inside_ae R (a • u),inside_ae R u,
    Lp.coeFn_smul a u,Lp.coeFn_smul a (inside R u)] with x h1 h2 h3 h4
  rw [h1,h4,Pi.smul_apply,h2]
  by_cases h : x ∈ Icc (-R) R <;> simp [h,h3]

theorem escape_closure (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A)
    (hb : IsSelfAdjoint B) (hB : Side W B)
    (hc : IsSelfAdjoint C) (hC : Side (fun x => W (-x)) C)
    (hu : Dynamics U) (gu : Generates A U)
    (hv : Dynamics V) (gv : Generates B V) (ht : Dynamics T) (gt : Generates C T)
    (hz : z ∈ spaceAC U) {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (hl : Tendsto (fun t => r t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    Tendsto (fun t => ‖inside (r t) (U t z)‖) (atBot ⊔ atTop) (𝓝 0) := by
  let D : Set Line := {x | ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ ρ ≪ volume ∧ Law U x ρ}
  have hspan (x : Line) (hx : x ∈ Submodule.span ℂ D) :
      Tendsto (fun t => inside (r t) (U t x)) (atBot ⊔ atTop) (𝓝 0) := by
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨ρ,hρ,hac,hx'⟩ := h
      have he := full_escape hm hw ha hA hb hB hc hC hu gu hv gv ht gt hx' hac hr hl
      simp_rw [← inside_sq] at he
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using he.sqrt
    | zero =>
      have he (R : ℝ) : inside R 0 = 0 := by simpa using inside_smul R (0 : ℂ) (0 : Line)
      simpa only [map_zero,he] using
        (tendsto_const_nhds (x := (0:Line)) (f := (atBot ⊔ atTop : Filter ℝ)))
    | add x y _ _ h1 h2 =>
      simp_rw [map_add,inside_add]
      simpa only [add_zero] using h1.add h2
    | smul a x _ h1 =>
      simp_rw [map_smul,inside_smul]
      simpa only [smul_zero] using h1.const_smul a
  change z ∈ closure (↑(Submodule.span ℂ D) : Set Line) at hz
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ =>
    h.trans_le (norm_nonneg _),?_⟩
  intro ε hε
  obtain ⟨x,hx,hd⟩ := Metric.mem_closure_iff.mp hz _ (half_pos hε)
  rw [dist_eq_norm] at hd
  have he := (hspan x hx).norm
  rw [norm_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (half_pos hε))] with t ht'
  have hsum : inside (r t) (U t z) = inside (r t) (U t x) + inside (r t) (U t (z-x)) := by
    rw [← inside_add,← map_add,add_sub_cancel]
  rw [hsum]
  refine (norm_add_le _ _).trans_lt ((add_lt_add ht' ?_).trans_eq (add_halves ε))
  exact (inside_le _ _).trans_lt (by rw [group_norm hu]; exact hd)

theorem mixed_closure (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A)
    (hb : IsSelfAdjoint B) (hB : Side W B)
    (hc : IsSelfAdjoint C) (hC : Side (fun x => W (-x)) C)
    (hu : Dynamics U) (gu : Generates A U)
    (hv : Dynamics V) (gv : Generates B V) (ht : Dynamics T) (gt : Generates C T)
    {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (hl : Tendsto (fun t => r t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    ‖project U z‖^2 ≤ liminf (fun t => outside (r t) (U t z)) (atBot ⊔ atTop) := by
  let a := project U z
  have ht := escape_closure hm hw ha hA hb hB hc hC hu gu hv gv ht gt
    ((spaceAC U).starProjection_apply_mem z) hr hl
  have hs := ((ht.add_const ‖z-a‖).pow 2).const_sub (‖z‖^2)
  have hp : ‖z‖^2 - (0 + ‖z-a‖)^2 = ‖a‖^2 := by
    have ho := Submodule.starProjection_inner_eq_zero z _ ((spaceAC U).starProjection_apply_mem z)
    have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
    rw [sub_add_cancel] at hh
    simp only [← sq] at hh
    rw [zero_add,hh]
    exact add_sub_cancel_left _ _
  rw [hp] at hs
  change ‖a‖^2 ≤ _
  rw [← hs.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall (fun t => lower hu z a t (r t)))
    hs.isBoundedUnder_ge ?_
  apply isCoboundedUnder_ge_of_le _ (x := ‖z‖^2)
  intro t
  rw [outside_eq,group_norm hu]
  exact sub_le_self _ (sq_nonneg _)

theorem speed_closure (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A)
    (hb : IsSelfAdjoint B) (hB : Side W B)
    (hc : IsSelfAdjoint C) (hC : Side (fun x => W (-x)) C)
    (hu : Dynamics U) (gu : Generates A U)
    (hv : Dynamics V) (gv : Generates B V) (ht : Dynamics T) (gt : Generates C T)
    {b : ℝ} (h : b < ‖project U z‖^2) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ t in atBot ⊔ atTop, b ≤ outside (v * |t|) (U t z) := by
  rw [← cocompact_eq_atBot_atTop]
  apply Lattice.speed_of_windows (F := fun t r => outside r (U t z))
  intro r hr hl
  rw [cocompact_eq_atBot_atTop] at hl ⊢
  have he := mixed_closure (z := z) hm hw ha hA hb hB hc hC hu gu hv gv ht gt hr hl
  exact (eventually_lt_of_lt_liminf (h.trans_le he)
    ⟨0,eventually_map.mpr (Eventually.of_forall fun t => outside_nonneg _ _)⟩).mono
      (fun _ h' => h'.le)

theorem ballistic_closure (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A)
    (hb : IsSelfAdjoint B) (hB : Side W B)
    (hc : IsSelfAdjoint C) (hC : Side (fun x => W (-x)) C)
    (hu : Dynamics U) (gu : Generates A U)
    (hv : Dynamics V) (gv : Generates B V) (ht : Dynamics T) (gt : Generates C T)
    (h : 0 < ‖project U z‖^2) :
    ∃ v c : ℝ, 0 < v ∧ 0 < c ∧ ∀ᶠ t in atBot ⊔ atTop,
      ‖project U z‖^2 / 2 ≤ outside (v * |t|) (U t z) ∧
      ENNReal.ofReal (c * t^2) ≤ second (U t z) := by
  obtain ⟨v,hv',he⟩ := speed_closure hm hw ha hA hb hB hc hC hu gu hv gv ht gt (half_lt_self h)
  refine ⟨v,v^2 * (‖project U z‖^2 / 2),hv',mul_pos (sq_pos_of_pos hv') (half_pos h),?_⟩
  filter_upwards [he] with t hx
  refine ⟨hx, le_trans ?_ (moment_tail (mul_nonneg hv'.le (abs_nonneg t)) (U t z))⟩
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow,sq_abs,mul_right_comm (v^2)]
  exact mul_le_mul_of_nonneg_left hx (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end LocalisationII.Separation

#print axioms LocalisationII.Separation.inside_add
#print axioms LocalisationII.Separation.inside_smul
#print axioms LocalisationII.Separation.escape_closure
#print axioms LocalisationII.Separation.mixed_closure
#print axioms LocalisationII.Separation.speed_closure
#print axioms LocalisationII.Separation.ballistic_closure
