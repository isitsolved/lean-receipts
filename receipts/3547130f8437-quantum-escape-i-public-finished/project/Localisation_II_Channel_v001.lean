import Localisation_II_Uncut_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {W : ℝ → ℝ} {M : ℝ} {B : Space →ₗ.[ℂ] Space} {V : ℝ → Space →L[ℂ] Space}
  {l : Filter ℝ}
variable {A : Line →ₗ.[ℂ] Line} {U : ℝ → Line →L[ℂ] Line} {P : Line →L[ℂ] Space}
  {z : Line}

/-! Assemble all the launches in the cyclic subspace before concluding
absolute continuity. Strong convergence alone is used only for existence. -/

variable {K : Lp ℂ 2 μ →ₗᵢ[ℂ] Line}

theorem wave_map [l.NeBot] (hl : ∀ s : ℝ, Tendsto (fun t => t+s) l l)
    (hu : Dynamics U) (hK : ∀ t, K (char μ t) = U t z) (hv : Dynamics V)
    (he : ∀ x, ∃ y, Tendsto (fun t => V (-t) (P (U t (K x)))) l (𝓝 y)) :
    ∃ R : Lp ℂ 2 μ →L[ℂ] Space,
      (∀ x, Tendsto (fun t => V (-t) (P (U t (K x)))) l (𝓝 (R x))) ∧
      ∀ t x, R (rotate μ t x) = V t (R x) := by
  choose f hf using he
  let R : Lp ℂ 2 μ →ₗ[ℂ] Space :=
    { toFun := f
      map_add' := by
        intro x y
        apply tendsto_nhds_unique (hf _)
        apply ((hf x).add (hf y)).congr'
        filter_upwards with t
        simp only [map_add]
      map_smul' := by
        intro c x
        apply tendsto_nhds_unique (hf _)
        apply ((hf x).const_smul c).congr'
        filter_upwards with t
        simp only [map_smul] }
  have hb (x) : ‖R x‖ ≤ ‖P‖ * ‖x‖ := by
    refine le_of_tendsto (hf x).norm (Eventually.of_forall ?_)
    intro t
    rw [group_norm hv]
    exact (P.le_opNorm _).trans_eq (by rw [group_norm hu,K.norm_map])
  refine ⟨R.mkContinuous ‖P‖ hb,hf,?_⟩
  intro t x
  apply tendsto_nhds_unique (hf (rotate μ t x))
  refine (((V t).continuous.continuousAt.tendsto.comp ((hf x).comp (hl t)))).congr' ?_
  filter_upwards with s
  simp only [Function.comp_apply,← hv.add,show t + -(s+t) = -s by ring,
    ← transport hu hK,← hu.add]

open scoped ComplexOrder

theorem wave_law {J : Lp ℂ 2 μ →L[ℂ] Space}
    (hu : Dynamics U) (hK : ∀ t, K (char μ t) = U t z) (hv : Dynamics V)
    (hJ : ∀ t x, J (rotate μ t x) = V t (J x)) (f : Lp ℂ 2 μ) :
    ∃ y : Lp ℂ 2 μ, Law V (J f) (weighted y) := by
  have move (t) (x y : Lp ℂ 2 μ) :
      ⟪rotate μ t x,y⟫_ℂ = ⟪x,rotate μ (-t) y⟫_ℂ := by
    rw [← K.inner_map_map,← K.inner_map_map x,← transport hu hK,← transport hu hK,
      ← hu.isom (-t) (U t _),← hu.add,neg_add_cancel,hu.start]
  let P := (ContinuousLinearMap.adjoint J).comp J
  have hp : 0 ≤ P :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_adjoint_comp_self J)
  have he (x y : Lp ℂ 2 μ) : ⟪P x,y⟫_ℂ = ⟪J x,J y⟫_ℂ := ContinuousLinearMap.adjoint_inner_left J y (J x)
  have hc (t) : Commute P (rotate μ t) := by
    change P * rotate μ t = rotate μ t * P
    ext x : 1
    apply ext_inner_right ℂ
    intro y
    change ⟪P (rotate μ t x),y⟫_ℂ = ⟪rotate μ t (P x),y⟫_ℂ
    rw [move,he,he,hJ,hJ,← hv.isom (-t) (V t (J x)),← hv.add,neg_add_cancel,hv.start]
  obtain ⟨Q,hq,hh,hcomm⟩ := comm_root P hp
  refine ⟨Q f,?_⟩
  intro t
  have ht : Commute Q (rotate μ t) := hcomm _ (hc t)
  have hx : Q (rotate μ t f) = rotate μ t (Q f) := congrArg (fun L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => L f) ht.eq
  rw [← weighted_rotate (Q f) t,← hJ t f,← he f,← hh f,Scatter.self_symm hq,hx]

theorem channel (hW : Potential W M) (hb : IsSelfAdjoint B) (hB : Side W B)
    (hv : Dynamics V) (hg : Generates B V)
    (ha : IsSelfAdjoint A)
    (hP : ∀ u : A.domain, ∃ a b, Profile W (P u) (P (A u)) a b)
    (hu : Dynamics U) (gu : Generates A U)
    (hz : Law U z μ) (hac : μ ≪ volume) (hl : l = atTop ∨ l = atBot) :
    ∃ v : Space, (∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν ≪ volume ∧ Law V v ν) ∧
      Tendsto (fun t => dist (P (U t z)) (V t v)) l (𝓝 0) := by
  have : l.NeBot := by rcases hl with rfl | rfl <;> infer_instance
  have hl' (s : ℝ) : Tendsto (fun t => t+s) l l := by
    rcases hl with rfl | rfl
    · exact tendsto_atTop_add_const_right _ s tendsto_id
    · exact tendsto_atBot_add_const_right _ s tendsto_id
  obtain ⟨K,hK⟩ := cyclic hu hz
  obtain ⟨J,hJ,hJ'⟩ := wave_map hl' hu hK hv (P := P) (fun f =>
    channel_limit hW hb hB hv hg ha hP hu gu (weighted_launch hu hK f)
      ((weighted_ac f).trans hac) hl)
  obtain ⟨y,hy⟩ := wave_law hu hK hv hJ' (char μ 0)
  refine ⟨J (char μ 0),⟨_,inferInstance,(weighted_ac y).trans hac,hy⟩,?_⟩
  have hh := hJ (char μ 0)
  rw [hK,hu.start,tendsto_iff_dist_tendsto_zero] at hh
  refine hh.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [dist_eq_norm,dist_eq_norm,← group_norm hv t,map_sub,← hv.add,add_neg_cancel,hv.start]

end LocalisationII.Separation
