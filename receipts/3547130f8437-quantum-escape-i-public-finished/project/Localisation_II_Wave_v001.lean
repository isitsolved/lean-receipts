import Localisation_II_Comparison_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Scatter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {B : G →L[ℂ] G} {J : H →L[ℂ] G} {a : H} {b : G} {z : H} {C : ℝ}

/-! Strong convergence for a rank-one defect, with no wave operator hypothesis. -/

omit [CompleteSpace G] in
theorem two_times {w d : ℝ → G} (hw : Continuous w) (hd : Continuous d)
    (h : ∀ t, HasDerivAt w (d t) t) {s t L ε : ℝ} (hL : 0 ≤ L)
    (h1 : ∀ r, (∫ x in (0:ℝ)..L, ‖⟪d (s+x),w (r+x)⟫_ℂ‖) < ε)
    (h2 : ∀ r, (∫ x in (0:ℝ)..L, ‖⟪d (t+x),w (r+x)⟫_ℂ‖) < ε) :
    dist (w s) (w t)^2 < dist (w (s+L)) (w (t+L))^2 + 8*ε := by
  have e (x : G) : (⟪x,x⟫_ℂ).re = ‖x‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((↑‖x‖:ℂ)^2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have ha := (abs_lt.mp (variation hw hd h hL (h1 s) (h1 s))).1
  have hb := (abs_lt.mp (variation hw hd h hL (h2 t) (h2 t))).1
  have hc := (abs_lt.mp (variation hw hd h hL (h1 t) (h2 s))).2
  rw [e,e] at ha hb
  rw [dist_eq_norm, dist_eq_norm, norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
  change ‖w s‖^2 - 2 * (⟪w s,w t⟫_ℂ).re + ‖w t‖^2 <
    ‖w (s+L)‖^2 - 2 * (⟪w (s+L),w (t+L)⟫_ℂ).re + ‖w (t+L)‖^2 + 8*ε
  linarith

theorem regular_cauchy (hb : IsSelfAdjoint B) (hs : Smooth A z C)
    (hj : ∀ x, J (A x) = B (J x) + ⟪a,x⟫_ℂ • b) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, ∀ s t : ℝ, T ≤ s → s ≤ t →
      dist (waveMap A B J z s) (waveMap A B J z t) < ε := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (edge_integral hb hs J a b (ε := ε^2/16) (by positivity))
  refine ⟨T,?_⟩
  intro s t hts hst
  obtain ⟨L,hL,hl⟩ := late_gap hb hs hj s t hst (half_pos he)
  have h1 := two_times (wave_cont _ _ _ _) (edge_cont _ _ _ _ _)
    (wave_deriv hj z) hL (fun r => hT s hts r L hL) (fun r => hT t (hts.trans hst) r L hL)
  have h2 := pow_le_pow_left₀ dist_nonneg hl.le 2
  exact lt_of_not_ge fun hn => by nlinarith [pow_le_pow_left₀ he.le hn 2]

theorem wave_stability (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (J : H →L[ℂ] G)
    (v w : H) (t : ℝ) :
    dist (waveMap A B J v t) (waveMap A B J w t) ≤ ‖J‖ * dist v w := by
  rw [dist_eq_norm, dist_eq_norm, waveMap, waveMap, ← map_sub, ← map_sub, ← map_sub, U_norm hb]
  exact (J.le_opNorm _).trans_eq (by rw [U_norm ha])

theorem rank_one_limit (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hj : ∀ x, J (A x) = B (J x) + ⟪a,x⟫_ℂ • b)
    (hz : endpointMeasure ha z ≪ volume) :
    ∃ v : G, Tendsto (waveMap A B J z) atTop (𝓝 v) := by
  apply CompleteSpace.complete
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance,?_⟩
  intro ε he
  obtain ⟨w,hw,C,hs⟩ := dense_smooth ha z hz (ε := ε/3/(‖J‖+1)) (by positivity)
  have hv : ‖J‖ * dist w z < ε/3 := by
    have hl := (lt_div_iff₀ (by positivity : 0 < ‖J‖+1)).mp hw
    nlinarith [dist_nonneg (x := w) (y := z)]
  obtain ⟨T,hT⟩ := regular_cauchy hb hs hj (ε := ε/3) (by positivity)
  let F := waveMap A B J z
  let P := waveMap A B J w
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

theorem asymptote (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hj : ∀ x, J (A x) = B (J x) + ⟪a,x⟫_ℂ • b)
    (hz : endpointMeasure ha z ≪ volume) :
    ∃ v : G, Tendsto (fun t => dist (J (U A t z)) (U B t v)) atTop (𝓝 0) := by
  obtain ⟨v,hv⟩ := rank_one_limit ha hb hj hz
  refine ⟨v, (tendsto_iff_dist_tendsto_zero.mp hv).congr' ?_⟩
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [dist_eq_norm, dist_eq_norm, ← U_norm hb t, map_sub, waveMap, ← U_add, add_neg_cancel, U_zero]

theorem U_neg (A : H →L[ℂ] H) (t : ℝ) : U (-A) t = U A (-t) := by
  simp only [U, neg_smul, smul_neg]

theorem reflect (ha : IsSelfAdjoint A) (z : H) :
    endpointMeasure ha.neg z = (endpointMeasure ha z).map Neg.neg := by
  apply Measure.ext_of_charFun
  funext t
  rw [characteristic ha.neg, U_neg, ← characteristic ha, charFun_apply_real, charFun_apply_real,
    integral_map measurable_neg.aemeasurable (by fun_prop : Continuous
      (fun x : ℝ => Complex.exp ((t:ℂ)*x*Complex.I))).aestronglyMeasurable]
  simp

theorem asymptote_back (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hj : ∀ x, J (A x) = B (J x) + ⟪a,x⟫_ℂ • b)
    (hz : endpointMeasure ha z ≪ volume) :
    ∃ v : G, Tendsto (fun t => dist (J (U A t z)) (U B t v)) atBot (𝓝 0) := by
  have hm : endpointMeasure ha.neg z ≪ volume := by
    rw [reflect]
    simpa only [Measure.map_neg_eq_self] using hz.map measurable_neg
  have he (x : H) : J ((-A) x) = (-B) (J x) + ⟪a,x⟫_ℂ • (-b) := by
    change J (-(A x)) = -(B (J x)) + _
    rw [map_neg, hj, smul_neg]
    abel
  obtain ⟨v,hv⟩ := asymptote ha.neg hb.neg he hm
  refine ⟨v,?_⟩
  simpa only [Function.comp_def, U_neg, neg_neg] using hv.comp
    (tendsto_neg_atBot_atTop (G := ℝ))
end LocalisationII.Scatter
