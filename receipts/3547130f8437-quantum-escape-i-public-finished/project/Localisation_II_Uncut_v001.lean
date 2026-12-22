import Localisation_II_Launch_v001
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

/-! The cutoff error is uniform in time. No energy moment of the launch is needed. -/

theorem channel_limit (hW : Potential W M) (hb : IsSelfAdjoint B) (hB : Side W B)
    (hv : Dynamics V) (hg : Generates B V)
    (ha : IsSelfAdjoint A)
    (hP : ∀ u : A.domain, ∃ a b, Profile W (P u) (P (A u)) a b)
    (hu : Dynamics U) (gu : Generates A U)
    (hz : Law U z μ) (hac : μ ≪ volume) (hl : l = atTop ∨ l = atBot) :
    ∃ v, Tendsto (fun t => V (-t) (P (U t z))) l (𝓝 v) := by
  have : l.NeBot := by rcases hl with rfl | rfl <;> infer_instance
  obtain ⟨K,hK⟩ := cyclic hu hz
  apply approx_limit
  intro ε hε
  have ht := (tail_zero (memLp_const (μ := μ) (p := 2) (1:ℂ))).const_mul ‖P‖
  rw [mul_zero] at ht
  obtain ⟨b,he⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  let S := Icc (-b) b
  let ρ := μ.restrict S
  let L := K.comp (put μ (show MeasurableSet S from measurableSet_Icc))
  have hL (t f) : U t (L f) = L (rotate ρ t f) := by
    change U t (K (put μ measurableSet_Icc f)) = K (put μ measurableSet_Icc _)
    rw [transport hu hK,put_rotate]
  have hi : ∀ᵐ E ∂ρ, |E| ≤ b := (ae_restrict_mem measurableSet_Icc).mono fun _ h => abs_le.mpr h
  have hρ : ρ ≪ volume := (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hac
  let J := P.comp L.toContinuousLinearMap
  have hj (f) : ∃ a d, Profile W (J f) (J (energy hi f)) a d := by
    obtain ⟨u,hu',hA'⟩ := generator_graph ha hu gu (generator L hL hi f)
    have hh := hP u
    rw [hu',hA'] at hh
    exact hh
  obtain ⟨v,_,hv'⟩ := channel_band hW hb hB hv hg hi hρ J hj hl
  refine ⟨fun t => V (-t) (J (char ρ t)),⟨v,?_⟩,?_⟩
  · refine tendsto_iff_dist_tendsto_zero.mpr (hv'.congr' (Eventually.of_forall fun t => ?_))
    dsimp only
    rw [dist_eq_norm,dist_eq_norm,← group_norm hv t (V (-t) _ - v),map_sub,← hv.add,
      add_neg_cancel,hv.start]
  intro t
  change dist (V (-t) (P (U t z))) (V (-t) (P (K (put μ measurableSet_Icc (char ρ t))))) < _
  rw [dist_eq_norm,← map_sub,group_norm hv,← hK,← map_sub]
  refine (P.le_opNorm _).trans_lt ?_
  rw [← map_sub,K.norm_map,← Real.sqrt_sq (norm_nonneg (char μ t - put μ measurableSet_Icc (char ρ t))),
    tail μ b t]
  exact he

omit [IsFiniteMeasure μ] in
theorem weighted_rotate (f : Lp ℂ 2 μ) : Law (rotate μ) f (weighted f) := by
  intro t
  rw [L2.inner_def,weighted,integral_withDensity_eq_integral_toReal_smul (weight_meas f)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [rotate_ae t f] with E he
  rw [he,RCLike.inner_apply,weight,ENNReal.toReal_ofReal (sq_nonneg _),
    Complex.real_smul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

theorem weighted_launch {K : Lp ℂ 2 μ →ₗᵢ[ℂ] Line} (hu : Dynamics U)
    (hK : ∀ t, K (char μ t) = U t z) (f : Lp ℂ 2 μ) :
    Law U (K f) (weighted f) := by
  intro t
  rw [transport hu hK,K.inner_map_map]
  exact weighted_rotate f t

end LocalisationII.Separation
