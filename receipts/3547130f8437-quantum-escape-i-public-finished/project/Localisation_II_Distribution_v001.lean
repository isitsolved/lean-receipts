import Localisation_II_LawProjection_v001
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

/-! Physical mass and comparison with the projected launch. -/

def inside (R : ℝ) (z : Line) : Line :=
  ((Lp.memLp z).indicator (measurableSet_Icc (a := -R) (b := R)).nullMeasurableSet).toLp _

theorem inside_ae (R : ℝ) (z : Line) :
    ∀ᵐ x ∂volume, inside R z x = (Icc (-R) R).indicator z x :=
  MemLp.coeFn_toLp _

theorem inside_sq (R : ℝ) (z : Line) :
    ‖inside R z‖^2 = ∫ x in Icc (-R) R, ‖z x‖^2 := by
  rw [norm_square,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [inside_ae R z] with x h
  rw [h]
  by_cases he : x ∈ Icc (-R) R <;> simp [he]

def outside (R : ℝ) (z : Line) := ∫ x in {x | R < |x|}, ‖z x‖^2

theorem outside_nonneg (R : ℝ) (z : Line) : 0 ≤ outside R z :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem sq_integrable (z : Line) : Integrable (fun x => ‖z x‖^2) volume :=
  (show MemLp z (↑(2:ℕ)) volume by simpa using Lp.memLp z).integrable_norm_pow (by decide)

theorem outside_eq (R : ℝ) (z : Line) : outside R z = ‖z‖^2 - ‖inside R z‖^2 := by
  have he : {x | R < |x|} = (Icc (-R) R)ᶜ := by
    ext x
    simp only [mem_ofPred_eq,mem_compl_iff,mem_Icc,← abs_le,not_le]
  rw [outside,he,eq_sub_iff_add_eq,add_comm,inside_sq,norm_square,
    integral_add_compl measurableSet_Icc (sq_integrable z)]

theorem inside_le (R : ℝ) (z : Line) : ‖inside R z‖ ≤ ‖z‖ := by
  have h := outside_nonneg R z
  rw [outside_eq] at h
  nlinarith [norm_nonneg z]

theorem lower (hu : Dynamics U) (z a : Line) (t R : ℝ) :
    ‖z‖^2 - (‖inside R (U t a)‖ + ‖z-a‖)^2 ≤ outside R (U t z) := by
  have he : inside R (U t z) = inside R (U t a) + inside R (U t (z-a)) := by
    apply Lp.ext
    filter_upwards [inside_ae R (U t z),inside_ae R (U t a),inside_ae R (U t (z-a)),
      Lp.coeFn_add (inside R (U t a)) (inside R (U t (z-a))),
      Lp.coeFn_add (U t a) (U t (z-a))] with x hx hy hz' ha h
    rw [← map_add,add_sub_cancel] at h
    rw [hx,ha,Pi.add_apply,hy,hz']
    by_cases hs : x ∈ Icc (-R) R <;> simp [hs,h]
  rw [outside_eq,group_norm hu]
  apply sub_le_sub_left
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [he]
  exact (norm_add_le _ _).trans
    (add_le_add le_rfl ((inside_le R _).trans_eq (group_norm hu t (z-a))))

theorem mixed_escape (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A)
    (hb : IsSelfAdjoint B) (hB : Side W B)
    (hc : IsSelfAdjoint C) (hC : Side (fun x => W (-x)) C)
    (hu : Dynamics U) (gu : Generates A U)
    (hv : Dynamics V) (gv : Generates B V) (ht : Dynamics T) (gt : Generates C T)
    (hz : Law U z μ)
    {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (hl : Tendsto (fun t => r t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    ‖project U z‖^2 ≤ liminf (fun t => outside (r t) (U t z)) (atBot ⊔ atTop) := by
  let a := project U z
  have : IsFiniteMeasure (volume.withDensity (μ.rnDeriv volume)) :=
    isFiniteMeasure_of_le _ (Measure.withDensity_rnDeriv_le μ volume)
  have he := full_escape hm hw ha hA hb hB hc hC hu gu hv gv ht gt
    (project_law hu hz).1 (withDensity_absolutelyContinuous _ _) hr hl
  have ht : Tendsto (fun t => ‖inside (r t) (U t a)‖) (atBot ⊔ atTop) (𝓝 0) := by
    simp_rw [← inside_sq] at he
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using he.sqrt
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

end LocalisationII.Separation
