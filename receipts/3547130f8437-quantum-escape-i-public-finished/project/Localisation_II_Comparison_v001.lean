import Localisation_II_Estimate_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Scatter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {B : G →L[ℂ] G} {J : H →L[ℂ] G} {a : H} {b : G} {z : H} {C : ℝ}

theorem edge_integral (hb : IsSelfAdjoint B) (hs : Smooth A z C)
    (J : H →L[ℂ] G) (a : H) (b : G) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in atTop, ∀ (t L : ℝ), 0 ≤ L →
      (∫ x in (0:ℝ)..L, ‖⟪edge A B a b z (s+x), waveMap A B J z (t+x)⟫_ℂ‖) < ε := by
  have hc := hs.1
  filter_upwards [small_product hs a (D := C * (‖J‖ * ‖b‖)^2) (by positivity) he] with s h
  intro t L hL
  simp_rw [edge_pair hb J a b z s t]
  let y := (ContinuousLinearMap.adjoint J) (U B (t + -s) b)
  refine h L hL (fun x => amplitude A z y (t+x)) ((amp_cont _ _ _).comp
    (continuous_const.add continuous_id)) ?_
  change (∫ x in (0:ℝ)..L, powerAt A z y (t+x)) ≤ _
  rw [intervalIntegral.integral_comp_add_left, add_zero]
  apply (hs.2 y t _ (le_add_of_nonneg_right hL)).trans
  have hy : ‖y‖ ≤ ‖J‖ * ‖b‖ := by
    simpa only [ContinuousLinearMap.adjoint.norm_map, U_norm hb, y] using
      (ContinuousLinearMap.adjoint J).le_opNorm (U B (t + -s) b)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hc

theorem late_gap (hb : IsSelfAdjoint B) (hs : Smooth A z C)
    (hj : ∀ x, J (A x) = B (J x) + ⟪a,x⟫_ℂ • b)
    (s t : ℝ) (hst : s ≤ t) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ dist (waveMap A B J z (s+L)) (waveMap A B J z (t+L)) < ε := by
  let d := edge A B a b z
  let w := waveMap A B J z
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
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => wave_deriv hj z x)
      ((edge_cont _ _ _ _ _).intervalIntegrable _ _)
  change ‖w _ - w _‖ < _
  rw [← eq]
  apply (intervalIntegral.norm_integral_le_integral_norm (add_le_add_left hst L)).trans_lt
  have eq' := intervalIntegral.integral_comp_add_left (a := 0) (b := t-s)
    (fun x => ‖d x‖) (s+L)
  rw [add_zero, show s+L+(t-s) = t+L by ring] at eq'
  rw [← eq']
  simpa only [d, edge_norm hb] using h

omit [CompleteSpace G] in
theorem variation {w d : ℝ → G} (hw : Continuous w) (hd : Continuous d)
    (h : ∀ t, HasDerivAt w (d t) t) {s t L ε : ℝ} (hL : 0 ≤ L)
    (h1 : (∫ x in (0:ℝ)..L, ‖⟪d (s+x),w (t+x)⟫_ℂ‖) < ε)
    (h2 : (∫ x in (0:ℝ)..L, ‖⟪d (t+x),w (s+x)⟫_ℂ‖) < ε) :
    |(⟪w (s+L), w (t+L)⟫_ℂ).re - (⟪w s,w t⟫_ℂ).re| < 2*ε := by
  let F := fun x => ⟪w (s+x),d (t+x)⟫_ℂ
  let P := fun x => ⟪d (s+x),w (t+x)⟫_ℂ
  have cf : Continuous F := by unfold F; fun_prop
  have cp : Continuous P := by unfold P; fun_prop
  have eq : (∫ x in (0:ℝ)..L, F x + P x) = ⟪w (s+L),w (t+L)⟫_ℂ - ⟪w s,w t⟫_ℂ := by
    have hi : ∀ x, HasDerivAt (fun u => ⟪w (s+u), w (t+u)⟫_ℂ) (F x + P x) x :=
      fun x => HasDerivAt.inner ℂ ((h _).comp_const_add s x) ((h _).comp_const_add t x)
    simpa only [add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := L) (f' := fun x => F x + P x) (fun x _ => hi x)
      ((cf.add cp).intervalIntegrable _ _)
  rw [← Complex.sub_re, ← eq, intervalIntegral.integral_add (cf.intervalIntegrable _ _)
    (cp.intervalIntegrable _ _)]
  apply (Complex.abs_re_le_norm _).trans_lt
  apply (norm_add_le _ _).trans_lt
  rw [two_mul]
  apply add_lt_add
  · apply (intervalIntegral.norm_integral_le_integral_norm hL).trans_lt
    simpa only [F, fun x => norm_inner_symm (𝕜 := ℂ) (w (s+x)) (d (t+x))] using h2
  · exact (intervalIntegral.norm_integral_le_integral_norm hL).trans_lt h1
end LocalisationII.Scatter
