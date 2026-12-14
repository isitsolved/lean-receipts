import FourierData

/-! §5. Uniform control of the change in the coefficient of G in (8).

The real inequalities are valid for all positive exponential arguments.
The estimate involving E in (9) cancels the factor E in N=LE, so that
the only loss from the uncentered term is of order M⁵/E. -/
noncomputable section
open Polynomial Real Trinomial.FiniteApplication Trinomial.FourierTrace Trinomial.FinalWindow
namespace Trinomial.Uniform

variable {p N k n : ℕ} {A : ℤ[X]} {M E L U : ℝ}

/-- Both sides of the reciprocal estimate follow from 1+x ≤ exp x,
at x and at -x. No small-argument hypothesis is needed. -/
theorem g_reciprocal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |1/b - 1/((1-(exp (a*b))⁻¹)/a)| ≤ a := by
  have hx : 0 < a*b := mul_pos ha hb
  have hu : 0 < 1-(exp (a*b))⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_exp_iff.mpr hx))
  have hlo : (1-(exp (a*b))⁻¹)/a ≤ b := by
    apply (div_le_iff₀ ha).mpr
    rw [← exp_neg]
    linarith [add_one_le_exp (-(a*b))]
  have hhi : b/(a*b+1) ≤ (1-(exp (a*b))⁻¹)/a := by
    have hi := one_div_le_one_div_of_le (by positivity) (add_one_le_exp (a*b))
    rw [one_div (exp _)] at hi
    rw [le_div_iff₀ ha,div_mul_eq_mul_div]
    have he : b*a/(a*b+1) = 1-1/(a*b+1) := by field_simp;ring
    rw [he]
    linarith
  have h1 := one_div_le_one_div_of_le (div_pos hu ha) hlo
  have h2 := one_div_le_one_div_of_le (by positivity) hhi
  rw [show 1/(b/(a*b+1)) = 1/b + a by field_simp;ring] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem g_denom_bound (d : Data p N k n A M E L U) :
    |1/log ((p:ℝ)^k)-1/denom p N k n| ≤ 2*n/(N+1:ℝ) := by
  have hm : 0 < M := by linarith [d.big]
  have hl : 0 < L := (pow_pos hm 200).trans_le d.llo
  have hb : 0 < log ((p:ℝ)^k) := (half_pos hl).trans_le d.blo
  have hn : 0 < n := d.nlo
  exact g_reciprocal (show 0 < step N n by unfold step; positivity) hb

/-- Equation (9), including the nonzero offset of the two-sided series. -/
theorem g_size (d : Data p N k n A M E L U) :
    |rawG A n| ≤ 96*E*M^7 + 3*L*M := by
  obtain ⟨s,hr,ha⟩ := d.tuple
  have hm : 0 < M := by linarith [d.big]
  have he : 0 < E := (pow_pos hm 10).trans_le d.elo
  have hn : (1:ℝ) ≤ n := by exact_mod_cast d.nlo
  have hln : 0 ≤ log (2*n) := log_nonneg (by linarith)
  have hlu : log (2*n) ≤ 2*M^2 := by
    have hh := log_le_sub_one_of_pos (show (0:ℝ) < 2*n by linarith)
    linarith [d.nhi]
  have hs : √(n:ℝ) ≤ M := sqrt_le_iff.mpr ⟨hm.le,d.nhi⟩
  have h9 : |rawG A n + offset A| ≤ 96*E*M^7 := by
    refine (estimate9 hr ha d.nlo).trans ?_
    calc
      _ ≤ 48 * (E*M^4) * M * (2*M^2) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left d.scaleE (by norm_num))
          hs (sqrt_nonneg _) (by positivity)) hlu hln (by positivity)
      _ = _ := by ring
  rw [← add_sub_cancel_right (rawG A n) (offset A)]
  exact (abs_sub _ _).trans (add_le_add h9 (d.height.trans d.bhi))

theorem g_correction_tight (d : Data p N k n A M E L U) :
    |2*(n:ℝ)*(1/log ((p:ℝ)^k)-1/denom p N k n)*rawG A n| ≤
      12*M^5/E + 384*M^11/L := by
  have hm : 0 < M := by linarith [d.big]
  have he : 0 < E := (pow_pos hm 10).trans_le d.elo
  have hl : 0 < L := (pow_pos hm 200).trans_le d.llo
  have hn : (0:ℝ) < N := d.shape.symm ▸ mul_pos hl he
  have hstep : 2*(n:ℝ)/(N+1) ≤ 2*M^2/(L*E) := by
    rw [← d.shape]
    exact (div_le_div_of_nonneg_left (by positivity) hn (by linarith : (N:ℝ) ≤ N+1)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left d.nhi (by norm_num)) hn.le)
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(n:ℝ))]
  calc
    _ ≤ 2*M^2*(2*M^2/(L*E))*(96*E*M^7 + 3*L*M) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left d.nhi (by norm_num))
        ((g_denom_bound d).trans hstep) (abs_nonneg _) (by positivity))
        (g_size d) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

theorem g_correction_sharp (d : Data p N k n A M E L U) :
    |2*(n:ℝ)*(1/log ((p:ℝ)^k)-1/denom p N k n)*rawG A n| ≤ M^6/E+M^12/L := by
  have hm : 0 < M := by linarith [d.big]
  have he : 0 < E := (pow_pos hm 10).trans_le d.elo
  have hl : 0 < L := (pow_pos hm 200).trans_le d.llo
  refine (g_correction_tight d).trans (add_le_add
    (div_le_div_of_nonneg_right ?_ he.le) (div_le_div_of_nonneg_right ?_ hl.le))
  · rw [show M^6 = M*M^5 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [d.big]) (by positivity)
  · rw [show M^12 = M*M^11 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [d.big]) (by positivity)

theorem g_correction (d : Data p N k n A M E L U) :
    |2*(n:ℝ)*(1/log ((p:ℝ)^k)-1/denom p N k n)*rawG A n| ≤ M^15/E+M^15/U^2 := by
  have hm : 1 ≤ M := by linarith [d.big]
  have he : 1 ≤ E := (one_le_pow₀ hm).trans d.elo
  have hu : 1 ≤ U := (one_le_pow₀ hm).trans d.ulo
  have hu' : 0 < U := by linarith
  have h₂ : U^2 ≤ L := (pow_le_pow_right₀ hu (by decide : 2 ≤ 4)).trans_eq d.fourth
  refine (g_correction_sharp d).trans (add_le_add ?_ ?_)
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hm (by decide)) (by linarith)
  · exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h₂).trans
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ hm (by decide)) (by positivity))

#print axioms g_reciprocal
#print axioms g_size
#print axioms g_correction_sharp
#print axioms g_correction
end Trinomial.Uniform
