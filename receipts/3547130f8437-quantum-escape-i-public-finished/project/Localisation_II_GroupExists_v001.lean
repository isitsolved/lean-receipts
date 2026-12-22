import Localisation_II_TimeDerivative_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {M c d : ℝ} {R S : H →L[ℂ] H}
variable {B : ℕ → H →L[ℂ] H} {V : ℝ → H →L[ℂ] H}
open Scatter

theorem group_from_limit (ha : IsSelfAdjoint A)
    (hb : ∀ n, IsSelfAdjoint (B n)) (hc : ∀ m n, Commute (B m) (B n))
    (hl : ∀ u : A.domain, Tendsto (fun n => B n u) atTop (𝓝 (A u)))
    (hv : ∀ t x, Tendsto (fun n => U (B n) t x) atTop (𝓝 (V t x))) :
    Dynamics V ∧ Generates A V := by
  obtain ⟨h0,hadd,hi,hd⟩ := orbit_group hb hv
  have hg := orbit_derivative hb hc hl hv
  refine ⟨⟨h0,hadd,hi,?_⟩,hg⟩
  intro x
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε he
  obtain ⟨y,hy,hxy⟩ := ha.dense_domain.exists_dist_lt x (show 0 < ε/3 by positivity)
  have ht : Tendsto (fun s => s-t) (𝓝 t) (𝓝 0) := by
    simpa using (show Tendsto (fun s => s) (𝓝 t) (𝓝 t) from tendsto_id).sub_const t
  have hh : Tendsto (fun s => V (s-t) y) (𝓝 t) (𝓝 y) := by
    have h := (hg ⟨y,hy⟩).continuousAt.tendsto.comp ht
    rw [h0] at h
    exact h
  filter_upwards [Metric.tendsto_nhds.mp hh (ε/3) (by positivity)] with s hs
  apply (dist_triangle4 _ (V s y) (V t y) _).trans_lt
  rw [hd,hd,dist_comm y,show s = t + (s-t) by ring,hadd,hd]
  linarith

theorem group_exists (ha : IsSelfAdjoint A) (hM : 0 ≤ M) (hf : FloorBound A M) :
    ∃ V : ℝ → H →L[ℂ] H, Dynamics V ∧ Generates A V := by
  obtain ⟨B,hb,hc,hl⟩ := regularizers ha hM hf
  obtain ⟨V,hv⟩ := orbit_map ha hb hc hl
  exact ⟨V,group_from_limit ha hb hc hl hv⟩

end LocalisationII.Separation
