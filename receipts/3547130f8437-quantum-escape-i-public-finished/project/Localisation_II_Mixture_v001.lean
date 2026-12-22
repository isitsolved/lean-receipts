import Localisation_II_Reading_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {W : ℝ → ℝ} {M B R : ℝ}

/-! The integral superposition solves the physical Dirichlet equation. -/

theorem mix_int (hW : Potential W M) (hB : 0 < B) (hb : ∀ᵐ E ∂μ, |E| ≤ B)
    (g f : Lp ℂ 2 μ) {v : ℝ → ℂ} (hv : IntegrableOn v (Icc 0 R)) :
    IntegrableOn (fun y => synth W g f y * v y) (Icc 0 R) ∧
    (∫ y in Icc 0 R, synth W g f y * v y) =
      ∫ E, (∫ y in Icc 0 R, term W g f E y * v y) ∂μ := by
  have h := joint hW hB hb g f hv
  have hh := h.integral_prod_right
  have he := integral_integral_swap h
  simp only [Function.uncurry,integral_mul_const] at hh he
  exact ⟨hh,he.symm⟩

omit [IsFiniteMeasure μ] in
theorem scalar_eq (hW : Potential W M) (E x : ℝ) (hx : 0 ≤ x) (c : ℂ) :
    c * conj (kernel W E x) =
      (x:ℂ)*c +
        ((∫ y in Icc 0 x, c * conj (kernel W E y) * (((x:ℂ)-y) * W y)) -
         (∫ y in Icc 0 x, (↑E*c) * conj (kernel W E y) * ((x:ℂ)-y))) := by
  have h0 := kernel_cont hW E x
  have hi : IntegrableOn (fun y : ℝ => c * conj (kernel W E y) * ((x:ℂ)-y)) (Icc 0 x) :=
    (continuousOn_const.mul ((Complex.continuous_conj.comp_continuousOn h0))).mul
      (by fun_prop) |>.integrableOn_Icc
  have hj : IntegrableOn (fun y : ℝ => c * conj (kernel W E y) * (((x:ℂ)-y) * W y))
      (Icc 0 x) := by
    simp only [← mul_assoc]
    apply hi.integrable.mul_bdd (c := M)
      (Complex.continuous_ofReal.measurable.comp hW.meas).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hW.bounded y hy.1
  have hk : IntegrableOn (fun y : ℝ => ((E:ℂ)*c) * conj (kernel W E y) * ((x:ℂ)-y))
      (Icc 0 x) := by
    simpa only [IntegrableOn,mul_assoc] using hi.integrable.const_mul (E:ℂ)
  rw [(kernel_dirichlet hW).eqn E x hx,map_add,Complex.conj_ofReal,mul_add,mul_comm c (x:ℂ),
    ← integral_sub hj hk,vol, ← integral_conj,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp only [map_mul,map_sub,Complex.conj_ofReal]
  ring

def forcing (W : ℝ → ℝ) (u v : ℝ → ℂ) (x y : ℝ) : ℂ :=
  ((x:ℂ)-y)*((W y:ℂ)*u y - v y)

theorem synth_eq (hW : Potential W M) (hB : 0 < B) (hb : ∀ᵐ E ∂μ, |E| ≤ B)
    (g f : Lp ℂ 2 μ) (x : ℝ) (hx : 0 ≤ x) :
    let F := forcing W (synth W g f) (synth W g (energy hb f)) x
    IntegrableOn F (Icc 0 x) ∧
    synth W g f x = (x:ℂ)*⟪g,f⟫_ℂ + ∫ y in Icc 0 x, F y := by
  let v := fun y : ℝ => ((x:ℂ)-y) * W y
  let w := fun y : ℝ => (x:ℂ)-y
  have hw : IntegrableOn w (Icc 0 x) := Continuous.integrableOn_Icc (by unfold w; fun_prop)
  have hv : IntegrableOn v (Icc 0 x) := by
    apply hw.integrable.mul_bdd (c := M)
      (Complex.continuous_ofReal.measurable.comp hW.meas).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs] using hW.bounded y hy.1
  obtain ⟨h1,e1⟩ := mix_int hW hB hb g f hv
  obtain ⟨h2,e2⟩ := mix_int hW hB hb g (energy hb f) hw
  have eq : forcing W (synth W g f) (synth W g (energy hb f)) x =
      fun y => synth W g f y * v y - synth W g (energy hb f) y * w y := by
    funext y
    unfold forcing v w
    ring
  dsimp only
  rw [eq]
  refine ⟨h1.sub h2,?_⟩
  have hi := (joint hW hB hb g f hv).integral_prod_left
  have hj := (joint hW hB hb g (energy hb f) hw).integral_prod_left
  simp only [Function.uncurry] at hi hj
  have ip : ⟪g,f⟫_ℂ = ∫ E, coeff g f E ∂μ := by rw [L2.inner_def]; rfl
  rw [integral_sub h1 h2,e1,e2,ip,← integral_const_mul,← integral_sub hi hj,
    ← integral_add ((coeff_int g f).const_mul _) (hi.sub' hj)]
  apply integral_congr_ae
  filter_upwards [energy_ae hb f] with E he
  have hk : coeff g (energy hb f) E = E * coeff g f E := by rw [coeff,he,coeff,mul_assoc]
  simp only [term,hk]
  exact scalar_eq hW E x hx (coeff g f E)

end LocalisationII.Orbit
