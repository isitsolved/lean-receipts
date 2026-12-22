import Localisation_II_Polynomial_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

/-!
# Specification check and controls for the polynomial-tests lemma

This check restates the conclusion without auxiliary definitions.
It uses degree (including bottom), the actual integral of the squared norm,
the usual complex exponential and the join of the two time directions.
-/

namespace LocalisationII.Check
open LocalisationII

theorem radius_iff (μ : Measure ℝ) (a b : ℝ) [IsFiniteMeasure (μ.restrict (Icc a b))]
    (p : ℂ[X]) :
    eLpNorm (val p) 2 (μ.restrict (Icc a b)) ≤ 2 ↔
    (∫ x in Icc a b, ‖p.eval (x : ℂ)‖ ^ 2 ∂μ) ≤ 4 := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (val_cont p).continuousOn
  have hm : MemLp (val p) 2 (μ.restrict (Icc a b)) := by
    apply MemLp.of_bound (val_cont p).aestronglyMeasurable B
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hB x hx
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hm,
    ENNReal.ofReal_le_iff_le_toReal (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow,
    Real.sqrt_le_iff, val]
  norm_num

/-- The statement in ordinary mathematical notation. -/
theorem specification (μ : Measure ℝ) (hac : μ ≪ volume) (a b : ℝ)
    [IsFiniteMeasure (μ.restrict (Icc a b))] (h : ℝ → ℂ)
    (hh : MemLp h 2 (μ.restrict (Icc a b))) (n : ℝ → ℕ)
    (hn : Tendsto (fun t : ℝ => (n t : ℝ) / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    Tendsto (fun t : ℝ => sSup {u : ℝ | ∃ p : ℂ[X], p.degree ≤ ↑(n t) ∧
      (∫ E in Icc a b, ‖p.eval (E : ℂ)‖^2 ∂μ) ≤ 4 ∧
      u = ‖∫ E in Icc a b, Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) *
        h E * conj (p.eval (E : ℂ)) ∂μ‖}) (atBot ⊔ atTop) (𝓝 0) := by
  rw [← cocompact_eq_atBot_atTop] at hn ⊢
  have e (t E : ℝ) : -Complex.I * (t : ℂ) * (E : ℂ) =
      ((-t*E : ℝ) : ℂ) * Complex.I := by push_cast; ring
  simp only [← Polynomial.natDegree_le_iff_degree_le, ← radius_iff, e]
  exact polynomial_tests (Measure.absolutelyContinuous_restrict.trans hac) hh hn

/-- Failure of cancellation with a unit atom and the constant test p = 1. -/
theorem atom_control (t : ℝ) :
    1 ≤ sSup (values (Measure.dirac 0) (fun _ => 1) 0 t) := by
  apply le_csSup (values_bounded (memLp_const _) _ _)
  refine ⟨1, by simp, ?_, ?_⟩
  · rw [show val (1 : ℂ[X]) = (fun _ => 1) by funext x; simp [val],
      eLpNorm_const' _ (by norm_num) (by norm_num)]
    norm_num
  · rw [integral_dirac]
    simp [wave, phase, val]

/-- Even for ordinary Lebesgue measure on [0,1], allowing h to depend on
time lets it cancel the phase. The counter-test again has degree zero. -/
theorem moving_input_control (t : ℝ) :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let g := fun x => conj (phase t x)
    MemLp g 2 μ ∧ 1 ≤ sSup (values μ g 0 t) := by
  intro μ g
  have hc : Continuous g := by
    have := phase_cont t
    unfold g
    fun_prop
  have hg : MemLp g 2 μ := MemLp.of_bound hc.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by simp [g, phase_norm])
  refine ⟨hg, le_csSup (values_bounded hg _ _) ⟨1, by simp, ?_, ?_⟩⟩
  · apply (radius_iff volume 0 1 _).mpr
    norm_num [setIntegral_const, Real.volume_real_Icc]
  · have he : wave t g (val 1) = fun _ => 1 := by
      funext x
      simp [wave, g, val, Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_norm]
    rw [he]
    norm_num [μ, setIntegral_const, Real.volume_real_Icc]

end LocalisationII.Check

#print axioms LocalisationII.crossing_count
#print axioms LocalisationII.clipped_limit
#print axioms LocalisationII.clipping_loss
#print axioms LocalisationII.polynomial_tests_uniform
#print axioms LocalisationII.values_bounded
#print axioms LocalisationII.polynomial_tests
#print axioms LocalisationII.polynomial_tests_interval
#print axioms LocalisationII.Check.specification
#print axioms LocalisationII.Check.atom_control
#print axioms LocalisationII.Check.moving_input_control
