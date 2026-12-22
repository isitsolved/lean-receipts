import Localisation_II_Channel_v001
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

/-! Full-line comparison, separately at either end of the time axis. -/

def join (v w : Space) := insertR v + mirror (insertR w)

theorem right_join (v w : Space) : pos (join v w) = v := by
  rw [join,map_add,pos_insert]
  exact (congrArg (v + ·) (neg_insert w)).trans (add_zero _)

theorem left_join (v w : Space) : neg (join v w) = w := by
  rw [join,map_add,neg_insert,zero_add]
  change pos (mirror (mirror (insertR _))) = _
  rw [mirror_twice,pos_insert]

theorem compare_sq (z : Line) (v w : Space) :
    dist z (join v w)^2 = dist (pos z) v ^ 2 + dist (neg z) w ^ 2 := by
  simp only [dist_eq_norm]
  rw [norm_split,map_sub,map_sub,right_join,left_join]

def Regular (V : ℝ → Space →L[ℂ] Space) (v : Space) : Prop :=
  ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν ≪ volume ∧ Law V v ν

theorem scattering (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A)
    (hb : IsSelfAdjoint B) (hB : Side W B)
    (hc : IsSelfAdjoint C) (hC : Side (fun x => W (-x)) C)
    (hu : Dynamics U) (gu : Generates A U)
    (hv : Dynamics V) (gv : Generates B V) (ht : Dynamics T) (gt : Generates C T)
    (hz : Law U z μ) (hac : μ ≪ volume)
    (hl : l = atTop ∨ l = atBot) :
    ∃ v w : Space, Regular V v ∧ Regular T w ∧
      Tendsto (fun t => dist (pos (U t z)) (V t v)) l (𝓝 0) ∧
      Tendsto (fun t => dist (neg (U t z)) (T t w)) l (𝓝 0) ∧
      Tendsto (fun t => dist (U t z) (join (V t v) (T t w))) l (𝓝 0) ∧
      ‖v‖^2 + ‖w‖^2 = ‖z‖^2 := by
  obtain ⟨h1,h2⟩ := potentials hm hw
  obtain ⟨v,hr,hv'⟩ := channel h1 hb hB hv gv ha (P := pos) (by
    intro u
    obtain ⟨a,b,h,_⟩ := hA u
    exact ⟨a,b,h⟩) hu gu hz hac hl
  obtain ⟨w,hl',hw'⟩ := channel h2 hc hC ht gt ha (P := neg) (by
    intro u
    obtain ⟨a,b,_,h⟩ := hA u
    exact ⟨a,-b,h⟩) hu gu hz hac hl
  have hd : Tendsto (fun t => dist (U t z) (join (V t v) (T t w))) l (𝓝 0) := by
    have he := (hv'.pow 2).add (hw'.pow 2)
    simp only [← compare_sq, zero_pow (by decide : 2 ≠ 0),add_zero] at he
    simpa only [Real.sqrt_sq dist_nonneg,Real.sqrt_zero] using he.sqrt
  refine ⟨v,w,hr,hl',hv',hw',hd,?_⟩
  have : l.NeBot := by rcases hl with rfl | rfl <;> infer_instance
  have hh : Tendsto (fun t => dist ‖U t z‖ ‖join (V t v) (T t w)‖) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd (fun _ => dist_nonneg)
      (fun t => (dist_norm_norm_le (U t z) (join (V t v) (T t w))).trans_eq
        (dist_eq_norm _ _).symm)
  have he (t) : ‖join (V t v) (T t w)‖ = √(‖v‖^2 + ‖w‖^2) := by
    rw [← Real.sqrt_sq (norm_nonneg (join _ _)),norm_split,right_join,left_join,
      group_norm hv,group_norm ht]
  simp_rw [he,group_norm hu] at hh
  have hz' := dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hh)
  rw [hz',Real.sq_sqrt (by positivity)]

end LocalisationII.Separation
