import Localisation_II_Slope_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ}
variable {W : ℝ → ℝ} {M B R : ℝ}

/-! Integrability controls for a superposition of regular solutions. -/
theorem cs (g f : Lp ℂ 2 μ) :
    (∫ E, ‖f E‖ * ‖g E‖ ∂μ) ≤ ‖f‖ * ‖g‖ := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp f (ENNReal.ofReal 2) μ by simpa using Lp.memLp f)
    (show MemLp g (ENNReal.ofReal 2) μ by simpa using Lp.memLp g)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, ← norm_square, Real.sqrt_sq (norm_nonneg _)] using h

def coeff (g f : Lp ℂ 2 μ) (E : ℝ) : ℂ := f E * conj (g E)

theorem coeff_int (g f : Lp ℂ 2 μ) : Integrable (coeff g f) μ := by
  apply ((Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm).mono'
    ((Lp.memLp f).aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.memLp g).aestronglyMeasurable))
  filter_upwards with E
  simp

theorem coeff_bound (g f : Lp ℂ 2 μ) : (∫ E, ‖coeff g f E‖ ∂μ) ≤ ‖f‖ * ‖g‖ := by
  simpa only [coeff,norm_mul,RCLike.norm_conj] using cs g f

def term (W : ℝ → ℝ) (g f : Lp ℂ 2 μ) (E x : ℝ) : ℂ :=
  coeff g f E * conj (kernel W E x)

def synth (W : ℝ → ℝ) (g f : Lp ℂ 2 μ) (x : ℝ) : ℂ :=
  ∫ E, term W g f E x ∂μ

theorem term_bound (hW : Potential W M) (hB : 0 < B) (g f : Lp ℂ 2 μ)
    {E x : ℝ} (he : |E| ≤ B) (hx : x ∈ Icc 0 R) :
    ‖term W g f E x‖ ≤ ‖coeff g f E‖ * (2 * Real.exp (rate (M+B)*R)) := by
  rw [term,norm_mul,RCLike.norm_conj]
  have ha := add_pos_of_nonneg_of_pos hW.nonneg hB
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (sol_bound (kernel_dirichlet hW) ha hx.1 (fun y hy =>
    (abs_sub _ _).trans (add_le_add (hW.bounded y hy.1) he))).trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hx.2 (by unfold rate; positivity))) (by norm_num)

theorem synth_bound (hW : Potential W M) (hB : 0 < B) (hb : ∀ᵐ E ∂μ, |E| ≤ B)
    (g f : Lp ℂ 2 μ) {x : ℝ} (hx : x ∈ Icc 0 R) :
    ‖synth W g f x‖ ≤ ‖f‖ * ‖g‖ * (2 * Real.exp (rate (M+B)*R)) := by
  let C := 2 * Real.exp (rate (M+B)*R)
  apply (norm_integral_le_of_norm_le ((coeff_int g f).norm.mul_const C)
    (hb.mono fun _ he => term_bound hW hB g f he hx)).trans
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (coeff_bound g f) (by unfold C; positivity)

theorem section_meas {F : ℝ → ℝ → ℂ} (h : Measurable (fun z : ℝ × ℝ => F z.1 z.2)) (x : ℝ) :
    Measurable (fun E => F E x) :=
  h.comp (show Measurable (fun E : ℝ => (E,x)) from measurable_id.prodMk measurable_const)

theorem term_int (hW : Potential W M) (hB : 0 < B) (hb : ∀ᵐ E ∂μ, |E| ≤ B)
    (g f : Lp ℂ 2 μ) {x : ℝ} (hx : 0 ≤ x) : Integrable (fun E => term W g f E x) μ := by
  have hs := section_meas (F := kernel W) (kernel_measurable hW) x
  apply ((coeff_int g f).norm.mul_const (2 * Real.exp (rate (M+B)*x))).mono'
    ((coeff_int g f).aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable hs.aestronglyMeasurable))
  exact hb.mono fun _ he => term_bound hW hB g f he ⟨hx,le_rfl⟩

theorem joint (hW : Potential W M) (hB : 0 < B) (hb : ∀ᵐ E ∂μ, |E| ≤ B)
    (g f : Lp ℂ 2 μ) {v : ℝ → ℂ} (hv : IntegrableOn v (Icc 0 R)) :
    Integrable (Function.uncurry (fun E x => term W g f E x * v x))
      (μ.prod (volume.restrict (Icc 0 R))) := by
  let C := 2 * Real.exp (rate (M+B)*R)
  have hs := Complex.continuous_conj.comp_aestronglyMeasurable
    (kernel_measurable hW).aestronglyMeasurable (μ := μ.prod (volume.restrict (Icc 0 R)))
  apply ((coeff_int g f).norm.mul_prod (hv.norm.const_mul C)).mono'
    (((coeff_int g f).aestronglyMeasurable.comp_fst.mul hs).mul hv.aestronglyMeasurable.comp_snd)
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hb,
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      (ae_restrict_mem (measurableSet_Icc (a := (0:ℝ)) (b := R)))] with z he hx
  change ‖term W g f z.1 z.2 * v z.2‖ ≤ _
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (term_bound hW hB g f he hx) (norm_nonneg _)

end LocalisationII.Orbit
