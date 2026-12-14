import GeneralBoth
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

noncomputable section
open Polynomial
namespace Trinomial

lemma no_inverse {d : ℕ} (hd : Even d) {z : ℂ} (hz : z ≠ 0)
    (h : z * (z^d + 1)^2 = 3) (ht : z⁻¹ * ((z⁻¹)^d + 1)^2 = 3) : False := by
  rw [inv_pow] at ht
  have htp : (z^d+1)^2 = 3*z*(z^d)^2 := by
    field_simp at ht
    linear_combination ht
  have hsq : (z^(d+1))^2 = 1 := by
    rw [pow_succ]
    linear_combination (h - z * htp) / 3
  have hu : ‖z‖ = 1 := by
    have hn := congrArg norm hsq
    rw [norm_pow,norm_pow,norm_one,← pow_mul] at hn
    exact (pow_left_inj₀ (norm_nonneg z) (by norm_num : (0:ℝ) ≤ 1)
      (by omega : (d+1)*2 ≠ 0)).mp (by simpa using hn)
  have heq : z^2 - 3*z + 2*z*z^(d+1) + 1 = 0 := by
    rw [pow_succ] at hsq ⊢
    linear_combination z*h - hsq
  rcases sq_eq_one_iff.mp hsq with hpos|hneg
  · have hc : z^3 = -1 := by
      rw [hpos] at heq
      linear_combination (z+1)*heq
    have he : (z^3)^(d+1) = 1 := by rw [← pow_mul,mul_comm,pow_mul,hpos,one_pow]
    rw [hc,pow_succ,hd.neg_one_pow] at he
    norm_num at he
  · rw [hneg] at heq
    have h5 : z^2+1 = 5*z := by linear_combination heq
    have hn := norm_add_le (z^2) 1
    rw [h5,norm_mul,norm_pow,hu,norm_one] at hn
    norm_num at hn

end Trinomial
