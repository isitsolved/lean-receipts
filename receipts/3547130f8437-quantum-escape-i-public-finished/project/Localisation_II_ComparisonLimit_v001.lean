import Localisation_II_ComparisonFlow_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

open Scatter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {A : H →L[ℂ] H} {V : ℝ → G →L[ℂ] G} {J : H →L[ℂ] G} {z a : H} {b : G} {C : ℝ}

/-! The limits on an entire source space give one intertwiner. -/

variable {l : Filter ℝ}

omit [CompleteSpace G] in
theorem path_iff (hv : Dynamics V) {v : G} :
    Tendsto (path A V J z) l (𝓝 v) ↔
    Tendsto (fun t => dist (J (U A t z)) (V t v)) l (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have he (t : ℝ) : dist (path A V J z t) v = dist (J (U A t z)) (V t v) := by
    rw [dist_eq_norm,dist_eq_norm,← group_norm hv t,map_sub,path,← hv.add,add_neg_cancel,hv.start]
  simp_rw [he]

omit [CompleteSpace G] in
theorem intertwiner [l.NeBot] (hl : ∀ s : ℝ, Tendsto (fun t => t+s) l l)
    (ha : IsSelfAdjoint A) (hv : Dynamics V)
    (he : ∀ x, ∃ y, Tendsto (path A V J x) l (𝓝 y)) :
    ∃ L : H →L[ℂ] G, (∀ x, Tendsto (path A V J x) l (𝓝 (L x))) ∧
      ∀ t x, L (U A t x) = V t (L x) := by
  choose f hf using he
  let R : H →ₗ[ℂ] G :=
    { toFun := f
      map_add' := by
        intro x y
        apply tendsto_nhds_unique (hf _)
        apply ((hf x).add (hf y)).congr'
        filter_upwards with t
        simp only [path,map_add]
      map_smul' := by
        intro c x
        apply tendsto_nhds_unique (hf _)
        apply ((hf x).const_smul c).congr'
        filter_upwards with t
        simp only [path,map_smul] }
  have hb (x) : ‖R x‖ ≤ ‖J‖ * ‖x‖ := by
    refine le_of_tendsto (hf x).norm (Eventually.of_forall ?_)
    intro t
    rw [path,group_norm hv]
    exact (J.le_opNorm _).trans_eq (by rw [U_norm ha])
  refine ⟨R.mkContinuous ‖J‖ hb,hf,?_⟩
  intro t x
  apply tendsto_nhds_unique (hf (U A t x))
  refine (((V t).continuous.continuousAt.tendsto.comp ((hf x).comp (hl t)))).congr' ?_
  filter_upwards with s
  simp only [Function.comp_apply,path,← hv.add,show t + -(s+t) = -s by ring,U_add]

theorem regular_map (ha : IsSelfAdjoint A) (hv : Dynamics V)
    (hj : Defect A V J a b) (hz : ∀ x, endpointMeasure ha x ≪ volume)
    (hl : l = atTop ∨ l = atBot) :
    ∃ L : H →L[ℂ] G, (∀ x, Tendsto (path A V J x) l (𝓝 (L x))) ∧
      ∀ t x, L (U A t x) = V t (L x) := by
  rcases hl with rfl | rfl
  · exact intertwiner (fun s => tendsto_atTop_add_const_right _ s tendsto_id) ha hv
      (fun x => rank_one_limit ha hv hj (hz x))
  · apply intertwiner (fun s => tendsto_atBot_add_const_right _ s tendsto_id) ha hv
    intro x
    obtain ⟨v,hv'⟩ := asymptote_back ha hv hj (hz x)
    exact ⟨v,(path_iff hv).mpr hv'⟩

end LocalisationII.Separation
