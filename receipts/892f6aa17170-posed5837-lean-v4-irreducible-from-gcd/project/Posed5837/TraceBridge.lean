import Posed5837.Section1
import Posed5837.Section4_6

/-! Bounds on the difference between the trace and the reciprocal trace of
a monic factor. The induction splits off one linear factor at a time and
therefore does not require a separability hypothesis. -/
noncomputable section
open Polynomial
namespace Posed5837

private theorem trace_norm_aux (B : ℂ[X]) (hB : B.Monic)
    (hroot : ∀ z : ℂ, B.eval z = 0 → 1 < ‖z‖ ∧ ‖z‖ < 2) :
    |(-B.nextCoeff + (derivative B).eval 0 / B.eval 0).re| ≤
      3 / (2 * Real.log 2) * Real.log ‖B.eval 0‖ := by
  by_cases hd : B.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hB hd]
    simp [Polynomial.nextCoeff]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root B (degree_ne_of_natDegree_ne hd)
  obtain ⟨hz1, hz2⟩ := hroot z hz
  have hz0 : z ≠ 0 := by intro h; norm_num [h] at hz1
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hz
  have hQm : Q.Monic := (monic_X_sub_C z).of_mul_monic_left (hQ ▸ hB)
  have hroots : ∀ w : ℂ, Q.eval w = 0 → 1 < ‖w‖ ∧ ‖w‖ < 2 := by
    intro w hw
    apply hroot
    rw [hQ, eval_mul, hw, mul_zero]
  have hQ0 : Q.eval 0 ≠ 0 := by
    intro h
    have := (hroots 0 h).1
    norm_num at this
  have hlt : Q.natDegree < B.natDegree := by
    rw [hQ, natDegree_mul (monic_X_sub_C z).ne_zero hQm.ne_zero, natDegree_X_sub_C]
    omega
  have ih := trace_norm_aux Q hQm hroots
  have heq : -B.nextCoeff + (derivative B).eval 0 / B.eval 0 =
      (z - z⁻¹) + (-Q.nextCoeff + (derivative Q).eval 0 / Q.eval 0) := by
    rw [hQ, (monic_X_sub_C z).nextCoeff_mul hQm, nextCoeff_X_sub_C, derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, eval_add, eval_mul,
      eval_one, eval_sub, eval_X, eval_C, zero_sub]
    field_simp
    ring
  rw [heq, Complex.add_re, hQ, eval_mul, eval_sub, eval_X, eval_C, zero_sub,
    norm_mul, norm_neg, Real.log_mul (norm_ne_zero_iff.mpr hz0) (norm_ne_zero_iff.mpr hQ0), mul_add]
  exact (abs_add_le _ _).trans (add_le_add (abs_re_sub_inv_le hz1 hz2) ih)
termination_by B.natDegree

theorem factor_trace_bound {A : ℤ[X]} (hA : A.Monic) (hd : 0 < A.natDegree)
    {r q : ℕ} (hq : 0 < q) (hconst : (A.eval 0).natAbs = q ^ r)
    (hdiv : A.eval 0 ∣ A.coeff 1)
    (hroots : ∀ z : ℂ, (A.map (Int.castRingHom ℂ)).eval z = 0 → 1 < ‖z‖ ∧ ‖z‖ < 2) :
    |(((-A.coeff (A.natDegree - 1) + A.coeff 1 / A.eval 0 : ℤ) : ℝ))| ≤
      (3 * (r : ℝ) / 2) * (Real.log q / Real.log 2) := by
  have h0 : ((A.eval 0 : ℤ) : ℂ) ≠ 0 := by
    have h : A.eval 0 ≠ 0 := by
      intro he
      rw [he, Int.natAbs_zero] at hconst
      exact (pow_ne_zero r hq.ne') hconst.symm
    exact_mod_cast h
  have hi : Function.Injective (Int.castRingHom ℂ) := by
    intro x y h
    change (x : ℂ) = (y : ℂ) at h
    exact_mod_cast h
  have h := trace_norm_aux _ (hA.map _) hroots
  rw [nextCoeff_map hi, nextCoeff_of_natDegree_pos hd, ← coeff_zero_eq_eval_zero,
    coeff_derivative, ← coeff_zero_eq_eval_zero, coeff_map, coeff_map, coeff_zero_eq_eval_zero] at h
  simp only [Nat.cast_zero, zero_add, mul_one, Int.coe_castRingHom] at h
  have hh : ‖((A.eval 0 : ℤ) : ℂ)‖ = (q : ℝ) ^ r := by
    rw [Complex.norm_intCast]
    have hv : ((q ^ r : ℕ) : ℤ) = |A.eval 0| := by rw [← hconst, Int.natCast_natAbs]
    exact_mod_cast hv.symm
  have hcast : (((-A.coeff (A.natDegree - 1) + A.coeff 1 / A.eval 0 : ℤ) : ℂ)) =
      -(A.coeff (A.natDegree - 1) : ℂ) + (A.coeff 1 : ℂ) / ((A.eval 0 : ℤ) : ℂ) := by
    rw [Int.cast_add, Int.cast_neg, Int.cast_div hdiv h0]
  rw [← hcast, Complex.intCast_re, hh, Real.log_pow] at h
  exact h.trans (by apply le_of_eq; ring)

end Posed5837
