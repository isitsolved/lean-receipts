import Localisation_II_Group_v001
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

/-! Translate both comparison times as in the bounded proof. The
target group is only used through its action on individual vectors. -/

omit [CompleteSpace G] in
theorem path_cont (hv : Dynamics V) (hj : Defect A V J a b) (z : H) :
    Continuous (path A V J z) := continuous_iff_continuousAt.mpr
      fun t => (path_deriv hv hj z t).continuousAt

omit [CompleteSpace G] in
theorem rate_cont (hv : Dynamics V) (A : H →L[ℂ] H) (a : H) (b : G) (z : H) :
    Continuous (rateVec A V a b z) := by
  have hc : Continuous (fun t : ℝ => V (-t) b) := (hv.cont b).comp continuous_neg
  exact Continuous.smul (by fun_prop : Continuous (fun t => -Complex.I * ⟪a,U A t z⟫_ℂ)) hc

omit [CompleteSpace G] in
theorem edge_norm (hb : Dynamics V) (a : H) (b : G) (z : H) (t : ℝ) :
    ‖rateVec A V a b z t‖ = amplitude A z a t * ‖b‖ := by
  rw [rateVec, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, group_norm hb]
  rfl

theorem edge_pair (hb : Dynamics V) (J : H →L[ℂ] G)
    (a : H) (b : G) (z : H) (s t x : ℝ) :
    ‖⟪rateVec A V a b z (s+x), path A V J z (t+x)⟫_ℂ‖ =
      amplitude A z a (s+x) *
      amplitude A z ((ContinuousLinearMap.adjoint J) (V (t + -s) b)) (t+x) := by
  rw [rateVec, path, inner_smul_left, norm_mul, RCLike.norm_conj, norm_mul, norm_neg,
    Complex.norm_I, one_mul, ← hb.isom (t+x), ← hb.add, ← hb.add, add_neg_cancel,
    hb.start, show t + x + -(s+x) = t + -s by ring]
  unfold amplitude
  rw [ContinuousLinearMap.adjoint_inner_left]

theorem edge_integral (hb : Dynamics V) (hs : Smooth A z C)
    (J : H →L[ℂ] G) (a : H) (b : G) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in atTop, ∀ (t L : ℝ), 0 ≤ L →
      (∫ x in (0:ℝ)..L, ‖⟪rateVec A V a b z (s+x), path A V J z (t+x)⟫_ℂ‖) < ε := by
  have hc := hs.1
  filter_upwards [small_product hs a (D := C * (‖J‖ * ‖b‖)^2) (by positivity) he] with s h
  intro t L hL
  simp_rw [edge_pair hb J a b z s t]
  let y := (ContinuousLinearMap.adjoint J) (V (t + -s) b)
  refine h L hL (fun x => amplitude A z y (t+x)) ((amp_cont _ _ _).comp
    (continuous_const.add continuous_id)) ?_
  change (∫ x in (0:ℝ)..L, powerAt A z y (t+x)) ≤ _
  rw [intervalIntegral.integral_comp_add_left, add_zero]
  apply (hs.2 y t _ (le_add_of_nonneg_right hL)).trans
  have hy : ‖y‖ ≤ ‖J‖ * ‖b‖ := by
    simpa only [ContinuousLinearMap.adjoint.norm_map, group_norm hb, y] using
      (ContinuousLinearMap.adjoint J).le_opNorm (V (t + -s) b)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hc

theorem late_gap (hb : Dynamics V) (hs : Smooth A z C)
    (hj : Defect A V J a b)
    (s t : ℝ) (hst : s ≤ t) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ dist (path A V J z (s+L)) (path A V J z (t+L)) < ε := by
  let d := rateVec A V a b z
  let w := path A V J z
  obtain ⟨p,hp⟩ := eventually_atTop.mp (small_product hs a
    (D := (t-s)*‖b‖^2) (mul_nonneg (sub_nonneg.mpr hst) (sq_nonneg _)) he)
  let L := max 0 (p-s)
  have hL : p ≤ s+L := by linarith [show p-s ≤ L from le_max_right _ _]
  have hl : 0 ≤ t-s := sub_nonneg.mpr hst
  have h := hp _ hL (t-s) hl (fun _ => ‖b‖) continuous_const (by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
  refine ⟨L, le_max_left _ _, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have eq : (∫ x in s+L..t+L, d x) = w (t+L) - w (s+L) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => path_deriv hb hj z x)
      ((rate_cont hb _ _ _ _).intervalIntegrable _ _)
  change ‖w _ - w _‖ < _
  rw [← eq]
  apply (intervalIntegral.norm_integral_le_integral_norm (add_le_add_left hst L)).trans_lt
  have eq' := intervalIntegral.integral_comp_add_left (a := 0) (b := t-s)
    (fun x => ‖d x‖) (s+L)
  rw [add_zero, show s+L+(t-s) = t+L by ring] at eq'
  rw [← eq']
  simpa only [d, edge_norm hb] using h


theorem regular_cauchy (hb : Dynamics V) (hs : Smooth A z C)
    (hj : Defect A V J a b) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, ∀ s t : ℝ, T ≤ s → s ≤ t →
      dist (path A V J z s) (path A V J z t) < ε := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (edge_integral hb hs J a b (ε := ε^2/16) (by positivity))
  refine ⟨T,?_⟩
  intro s t hts hst
  obtain ⟨L,hL,hl⟩ := late_gap hb hs hj s t hst (half_pos he)
  have h1 := two_times (path_cont hb hj _) (rate_cont hb _ _ _ _)
    (path_deriv hb hj z) hL (fun r => hT s hts r L hL) (fun r => hT t (hts.trans hst) r L hL)
  have h2 := pow_le_pow_left₀ dist_nonneg hl.le 2
  exact lt_of_not_ge fun hn => by nlinarith [pow_le_pow_left₀ he.le hn 2]

omit [CompleteSpace G] in
theorem wave_stability (ha : IsSelfAdjoint A) (hb : Dynamics V) (J : H →L[ℂ] G)
    (v w : H) (t : ℝ) :
    dist (path A V J v t) (path A V J w t) ≤ ‖J‖ * dist v w := by
  rw [dist_eq_norm, dist_eq_norm, path, path, ← map_sub, ← map_sub, ← map_sub, group_norm hb]
  exact (J.le_opNorm _).trans_eq (by rw [U_norm ha])

theorem rank_one_limit (ha : IsSelfAdjoint A) (hb : Dynamics V)
    (hj : Defect A V J a b)
    (hz : endpointMeasure ha z ≪ volume) :
    ∃ v : G, Tendsto (path A V J z) atTop (𝓝 v) := by
  apply CompleteSpace.complete
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance,?_⟩
  intro ε he
  obtain ⟨w,hw,C,hs⟩ := dense_smooth ha z hz (ε := ε/3/(‖J‖+1)) (by positivity)
  have hv : ‖J‖ * dist w z < ε/3 := by
    have hl := (lt_div_iff₀ (by positivity : 0 < ‖J‖+1)).mp hw
    nlinarith [dist_nonneg (x := w) (y := z)]
  obtain ⟨T,hT⟩ := regular_cauchy hb hs hj (ε := ε/3) (by positivity)
  let F := path A V J z
  let P := path A V J w
  have hq (s : ℝ) : dist (P s) (F s) < ε/3 := (wave_stability ha hb J w z s).trans_lt hv
  refine ⟨F '' Ici T, image_mem_map (Ici_mem_atTop _), ?_⟩
  rintro _ ⟨s,hs',rfl⟩ _ ⟨t,ht',rfl⟩
  have hst : dist (P s) (P t) < ε/3 := by
    rcases le_total s t with h|h
    · exact hT _ _ hs' h
    · rw [dist_comm]; exact hT _ _ ht' h
  apply (dist_triangle4 _ (P s) (P t) _).trans_lt
  rw [dist_comm (F s)]
  linarith [hq s, hq t]

theorem asymptote (ha : IsSelfAdjoint A) (hb : Dynamics V)
    (hj : Defect A V J a b)
    (hz : endpointMeasure ha z ≪ volume) :
    ∃ v : G, Tendsto (fun t => dist (J (U A t z)) (V t v)) atTop (𝓝 0) := by
  obtain ⟨v,hv⟩ := rank_one_limit ha hb hj hz
  refine ⟨v, (tendsto_iff_dist_tendsto_zero.mp hv).congr' ?_⟩
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [dist_eq_norm, dist_eq_norm, ← group_norm hb t, map_sub, path, ← hb.add, add_neg_cancel, hb.start]

omit [CompleteSpace G] in
theorem reverse_group (hv : Dynamics V) : Dynamics (fun t => V (-t)) where
  start := by simpa using hv.start
  add t s x := by rw [neg_add,hv.add]
  isom t := hv.isom (-t)
  cont x := (hv.cont x).comp continuous_neg

theorem asymptote_back (ha : IsSelfAdjoint A) (hb : Dynamics V)
    (hj : Defect A V J a b) (hz : endpointMeasure ha z ≪ volume) :
    ∃ v : G, Tendsto (fun t => dist (J (U A t z)) (V t v)) atBot (𝓝 0) := by
  have hm : endpointMeasure ha.neg z ≪ volume := by
    rw [Scatter.reflect]
    simpa only [Measure.map_neg_eq_self] using hz.map measurable_neg
  have he : Defect (-A) (fun t => V (-t)) J a (-b) := by
    intro x
    have h := hj x
    rw [show (0:ℝ) = 0-0 by simp] at h
    have hh := h.comp_const_sub 0 0
    rw [show (-A) x = -(A x) from rfl,map_neg,smul_neg,
      show -J (A x) - -(⟪a,x⟫_ℂ • b) = -(J (A x) - ⟪a,x⟫_ℂ • b) by abel,smul_neg]
    simpa only [zero_sub,neg_zero] using hh
  obtain ⟨v,hv⟩ := asymptote ha.neg (reverse_group hb) he hm
  refine ⟨v,?_⟩
  simpa only [Function.comp_def,U_neg,neg_neg] using hv.comp (tendsto_neg_atBot_atTop (G := ℝ))

end LocalisationII.Separation
