import Localisation_II_Cyclic_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-! Multiplication operators on the spectral side. -/

variable {m : ℝ → ℂ} {C : ℝ}

omit [IsFiniteMeasure μ] in
theorem mult_mem (hm : Measurable m) (h : ∀ᵐ E ∂μ, ‖m E‖ ≤ C) (f : Lp ℂ 2 μ) :
    MemLp (fun E => m E * f E) 2 μ := by
  apply ((Lp.memLp f).const_mul (C:ℂ)).of_le
    (hm.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
  filter_upwards [h] with E he
  rw [Pi.mul_apply,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (he.trans (le_abs_self _)) (norm_nonneg _)

def mult (hm : Measurable m) (h : ∀ᵐ E ∂μ, ‖m E‖ ≤ C) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    ({ toFun := fun f => (mult_mem hm h f).toLp _
       map_add' := by
         intro f g
         apply Lp.ext
         filter_upwards [(mult_mem hm h (f+g)).coeFn_toLp,
           Lp.coeFn_add ((mult_mem hm h f).toLp _) ((mult_mem hm h g).toLp _),
           (mult_mem hm h f).coeFn_toLp,(mult_mem hm h g).coeFn_toLp,Lp.coeFn_add f g]
           with E h1 h2 h3 h4 h5
         refine h1.trans (Eq.trans ?_ h2.symm)
         rw [h5, Pi.add_apply, Pi.add_apply, h3,h4,mul_add]
       map_smul' := by
         intro c f
         apply Lp.ext
         filter_upwards [(mult_mem hm h (c • f)).coeFn_toLp,
           Lp.coeFn_smul c ((mult_mem hm h f).toLp _),
           (mult_mem hm h f).coeFn_toLp,Lp.coeFn_smul c f] with E h1 h2 h3 h4
         refine h1.trans (Eq.trans ?_ h2.symm)
         simp [h4,h3,mul_left_comm] } :
      Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)
    C (by
      intro f
      by_cases hC : 0 ≤ C
      · refine le_trans (b := ‖(C:ℂ) • f‖) ?_ (by rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC])
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [(mult_mem hm h f).coeFn_toLp,Lp.coeFn_smul (C:ℂ) f,h] with E he hs hb
        change ‖(mult_mem hm h f).toLp _ E‖ ≤ _
        rw [he,hs, Pi.smul_apply,norm_smul, norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hb.trans (le_abs_self _)) (norm_nonneg _)
      · have hf : f = 0 := by
          apply Lp.ext
          filter_upwards [h] with E hb
          exact False.elim (hC ((norm_nonneg _).trans hb))
        rw [hf,map_zero,norm_zero,mul_zero])

omit [IsFiniteMeasure μ] in
theorem mult_ae (hm : Measurable m) (h : ∀ᵐ E ∂μ, ‖m E‖ ≤ C) (f : Lp ℂ 2 μ) :
    ∀ᵐ E ∂μ, mult hm h f E = m E * f E := (mult_mem hm h f).coeFn_toLp

def rotate (μ : Measure ℝ) (t : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  mult (phase_cont t).measurable (Eventually.of_forall fun E => (phase_norm t E).le)

omit [IsFiniteMeasure μ] in
theorem rotate_ae (t : ℝ) (f : Lp ℂ 2 μ) :
    ∀ᵐ E ∂μ, rotate μ t f E = phase t E * f E := mult_ae _ _ f

theorem rotate_char (s t : ℝ) : rotate μ s (char μ t) = char μ (s+t) := by
  apply Lp.ext
  filter_upwards [rotate_ae s (char μ t), char_ae μ t, char_ae μ (s+t)] with E h1 h2 h3
  rw [h1,h2,h3,phase_add]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {V : ℝ → H →L[ℂ] H} {z : H} {J : Lp ℂ 2 μ →ₗᵢ[ℂ] H}

omit [CompleteSpace H] in
theorem transport (hv : Dynamics V) (hj : ∀ t, J (char μ t) = V t z) (t : ℝ) (f : Lp ℂ 2 μ) :
    V t (J f) = J (rotate μ t f) := by
  apply (total μ).induction_on (p := fun u => V t (J u) = J (rotate μ t u)) f
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  intro c
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,rotate_char,hj,hv.add]

end LocalisationII.Orbit
