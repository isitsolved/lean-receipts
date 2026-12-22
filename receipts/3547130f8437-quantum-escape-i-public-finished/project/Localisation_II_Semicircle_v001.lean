import Localisation_II_Dynamics_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

/-!
# Free endpoint control

Compute the Jacobi moments of the semicircle law using E = 2 cos θ.
The proof keeps the two endpoints of the interval and the scale 2.
-/
namespace LocalisationII.Lattice.Free

def V : ℕ → ℝ := fun _ => 0

theorem bounded : ∀ j, |V j| ≤ 0 := fun _ => (abs_zero).le

def rho (x : ℝ) := Real.sqrt (4 - x^2) / (2 * Real.pi)

theorem rho_nonneg (x : ℝ) : 0 ≤ rho x := by unfold rho; positivity

theorem rho_cont : Continuous rho := by unfold rho; fun_prop

def law : Measure ℝ :=
  (volume.restrict (Icc (-2:ℝ) 2)).withDensity (fun x => ENNReal.ofReal (rho x))

instance finite_law : IsFiniteMeasure law := by
  have hi : Integrable rho (volume.restrict (Icc (-2:ℝ) 2)) :=
    rho_cont.continuousOn.integrableOn_compact isCompact_Icc
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall rho_nonneg)]
  exact ENNReal.ofReal_ne_top

theorem law_abs : law ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict

theorem law_ae : ∀ᵐ E ∂law, E ∈ Icc (-2:ℝ) 2 :=
  (ae_restrict_mem measurableSet_Icc).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

theorem sin_eval (n : ℕ) (x : ℝ) :
    (jac V n).eval (2*Real.cos x) * Real.sin x = Real.sin (((n:ℝ)+1)*x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [jac]
  | one =>
    simp only [jac, eval_sub, eval_X, eval_C, V, Nat.cast_one]
    rw [add_mul, one_mul, Real.sin_add]
    ring
  | more n h k =>
    rw [jac, eval_sub, eval_mul, eval_sub, eval_X, eval_C, V, sub_zero, sub_mul, mul_assoc, k, h]
    push_cast
    let a := ((n:ℝ)+1+1)*x
    have hm : ((n:ℝ)+1)*x = a - x := by unfold a; ring
    have hp : ((n:ℝ)+2+1)*x = a + x := by unfold a; ring
    rw [hm, hp, Real.sin_sub, Real.sin_add]
    unfold a
    ring

theorem cos_integral (n : ℕ) :
    (∫ x in (0:ℝ)..Real.pi, Real.cos ((n:ℝ)*x)) = if n = 0 then Real.pi else 0 := by
  by_cases hn : n = 0
  · subst n; simp
  rw [ite_eq_right hn]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hd (x : ℝ) : HasDerivAt (fun y => Real.sin ((n:ℝ)*y) / (n:ℝ))
      (Real.cos ((n:ℝ)*x)) x := by
    convert ((((hasDerivAt_id' x).const_mul (n:ℝ)).sin).div_const (n:ℝ)) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [Real.sin_nat_mul_pi]

theorem rho_cos {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    rho (2 * Real.cos x) = Real.sin x / Real.pi := by
  have he : 4 - (2 * Real.cos x)^2 = (2 * Real.sin x)^2 := by
    nlinarith [Real.sin_sq_add_cos_sq x]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
  rw [rho, he, Real.sqrt_sq (by positivity)]
  ring

theorem change_variable (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ E, f E ∂law) =
      ∫ x in (0:ℝ)..Real.pi, (2/Real.pi) * ((f (2*Real.cos x)*Real.sin x) * Real.sin x) := by
  let u := fun x => 2 * Real.cos x
  have hd (x : ℝ) : HasDerivAt u (2 * -Real.sin x) x := (Real.hasDerivAt_cos x).const_mul 2
  have he := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi)
    (f' := fun x => 2 * -Real.sin x) (fun x _ => hd x) (by fun_prop) (rho_cont.mul hf)
  have h0 : u 0 = 2 := by simp [u]
  have hπ : u Real.pi = -2 := by simp [u]
  rw [h0, hπ, intervalIntegral.integral_symm (-2) 2, intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2), Pi.mul_def] at he
  rw [law, integral_withDensity_eq_integral_toReal_smul rho_cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (rho_nonneg _), smul_eq_mul]
  rw [integral_Icc_eq_integral_Ioc]
  apply neg_injective
  rw [← he, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le Real.pi_pos.le] at hx
  dsimp [Function.comp_def, u]
  rw [rho_cos hx]
  ring

theorem law_jac (n : ℕ) :
    (∫ E, (jac V n).eval E ∂law) = if n = 0 then 1 else 0 := by
  rw [change_variable _ (jac V n).continuous]
  have he (x : ℝ) : 2 / Real.pi * (((jac V n).eval (2 * Real.cos x) * Real.sin x) * Real.sin x) =
      (Real.cos ((n:ℝ)*x) - Real.cos (((n+2:ℕ):ℝ)*x)) / Real.pi := by
    rw [sin_eval]
    let a := ((n:ℝ)+1)*x
    have h1 : (n:ℝ)*x = a-x := by unfold a; ring
    have h2 : ((n+2:ℕ):ℝ)*x = a+x := by push_cast; unfold a; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    unfold a
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    cos_integral, cos_integral, ite_eq_right (by omega : n + 2 ≠ 0), sub_zero]
  split
  · exact div_self Real.pi_ne_zero
  · exact zero_div _

end LocalisationII.Lattice.Free
