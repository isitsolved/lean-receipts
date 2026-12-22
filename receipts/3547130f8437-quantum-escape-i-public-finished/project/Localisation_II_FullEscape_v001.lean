import Localisation_II_Scattering_v001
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

theorem interval_split (z : Line) {R : ℝ} (hr : 0 ≤ R) :
    (∫ x in Icc (-R) R, ‖z x‖^2) =
      ‖window R (neg z)‖^2 + ‖window R (pos z)‖^2 := by
  have hi : Integrable (fun x => ‖z x‖^2) volume :=
    (show MemLp z (↑(2:ℕ)) volume by simpa using Lp.memLp z).integrable_norm_pow (by decide)
  have hn : (∫ x in Icc 0 R, ‖neg z x‖^2) = ∫ x in Icc 0 R, ‖z (-x)‖^2 := by
    apply integral_congr_ae
    filter_upwards [ae_mono (local_le R) (neg_ae z)] with x h
    rw [h]
  have hp : (∫ x in Icc 0 R, ‖pos z x‖^2) = ∫ x in Icc 0 R, ‖z x‖^2 := by
    apply integral_congr_ae
    filter_upwards [ae_mono (local_le R) (pos_ae z)] with x h
    rw [h]
  rw [window_sq,window_sq,hn,hp,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hr),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hr,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_comp_neg (fun x => ‖z x‖^2),neg_zero,
    intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable]

theorem compare_escape (hW : Potential W M) (hb : IsSelfAdjoint B) (hB : Side W B)
    (hv : Dynamics V) (hg : Generates B V)
    {v : Space} (hreg : Regular V v) {p : ℝ → Space}
    (hd : Tendsto (fun t => dist (p t) (V t v)) l (𝓝 0))
    (hle : l ≤ atBot ⊔ atTop) {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (hl : Tendsto (fun t => r t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    Tendsto (fun t => ‖window (r t) (p t)‖^2) l (𝓝 0) := by
  obtain ⟨ν,hν,hac,hv'⟩ := hreg
  have hh := ((physical hW hb hB hv hg hv' hac hr hl).1.mono_left hle).add hd
  rw [add_zero] at hh
  have he : Tendsto (fun t => ‖window (r t) (p t)‖) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun t => norm_nonneg _) (fun t => ?_)
    rw [dist_eq_norm]
    exact window_compare _ _ _
  simpa using he.pow 2

/-- Full-line, unfiltered, individual-time escape. No regularity of the
radius function and no moment assumptions on the launch. -/
theorem full_escape (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A)
    (hb : IsSelfAdjoint B) (hB : Side W B)
    (hc : IsSelfAdjoint C) (hC : Side (fun x => W (-x)) C)
    (hu : Dynamics U) (gu : Generates A U)
    (hv : Dynamics V) (gv : Generates B V) (ht : Dynamics T) (gt : Generates C T)
    (hz : Law U z μ) (hac : μ ≪ volume)
    {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (hl : Tendsto (fun t => r t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    Tendsto (fun t => ∫ x in Icc (-(r t)) (r t), ‖U t z x‖^2) (atBot ⊔ atTop) (𝓝 0) := by
  obtain ⟨h1,h2⟩ := potentials hm hw
  have go (f : Filter ℝ) (hf : f = atTop ∨ f = atBot) (hle : f ≤ atBot ⊔ atTop) :
      Tendsto (fun t => ∫ x in Icc (-(r t)) (r t), ‖U t z x‖^2) f (𝓝 0) := by
    obtain ⟨v,w,hv',hw',hr',hl',_⟩ := scattering hm hw ha hA hb hB hc hC hu gu hv gv ht gt hz hac hf
    have hn := compare_escape h2 hc hC ht gt hw' hl' hle hr hl
    have hp := compare_escape h1 hb hB hv gv hv' hr' hle hr hl
    have he := hn.add hp
    rw [add_zero] at he
    exact he.congr' (Eventually.of_forall fun t => (interval_split (U t z) (hr t)).symm)
  exact tendsto_sup.mpr ⟨go _ (Or.inr rfl) le_sup_left,go _ (Or.inl rfl) le_sup_right⟩

end LocalisationII.Separation
