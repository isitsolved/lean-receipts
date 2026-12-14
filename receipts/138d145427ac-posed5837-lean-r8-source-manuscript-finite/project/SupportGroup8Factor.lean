import SupportGroup8Twist
import Mathlib.Algebra.Polynomial.Reverse

/-! §7, equation (12), archimedean part. Work directly with the
remainder of -ε A₁* B₁ modulo Y^L + σ in the integral polynomial ring. -/
noncomputable section
namespace Trinomial.LabelSupport
open Polynomial
open scoped ComplexConjugate

variable {A B : ℤ[X]} {E L Q : ℕ} {σ : ℤ}

/-- The transformed polynomial in the variable Y = Q / X^E. -/
def transformed (L E Q : ℕ) (σ : ℤ) : ℤ[X] :=
  X * (1 + C σ * X ^ L) ^ E - C (Q:ℤ)

/-- Canonical integral representative in the signed cyclic quotient. -/
def signedU (L : ℕ) (σ : ℤ) (A B : ℤ[X]) : ℤ[X] :=
  (C (-A.coeff 0) * A.reverse * B) %ₘ (X ^ L + C σ)

lemma norm_eval_reverse (A : ℤ[X]) {t : ℂ} (ht : ‖t‖ = 1) :
    ‖A.reverse.eval₂ (Int.castRingHom ℂ) t‖ = ‖A.eval₂ (Int.castRingHom ℂ) t‖ := by
  have ht0 : t ≠ 0 := norm_ne_zero_iff.mp (by rw [ht]; exact one_ne_zero)
  let _ := invertibleOfNonzero (inv_ne_zero ht0)
  have hr := congrArg norm (eval₂_reverse_mul_pow (Int.castRingHom ℂ) t⁻¹ A)
  rw [invOf_eq_inv,inv_inv,norm_mul,norm_pow,norm_inv,ht,inv_one,one_pow,mul_one,
    Complex.inv_eq_conj ht] at hr
  have hh : A.eval₂ (Int.castRingHom ℂ) (conj t) =
      conj (A.eval₂ (Int.castRingHom ℂ) t) := by
    simp [eval₂_eq_sum,Polynomial.sum_def]
  rw [hr,hh,Complex.norm_conj]

lemma transformed_eval (hs : σ = 1 ∨ σ = -1) (he : 0 < E)
    {t : ℂ} (ht : t ^ L = -(σ:ℂ)) :
    (transformed L E Q σ).eval₂ (Int.castRingHom ℂ) t = -(Q:ℂ) := by
  have hz : 1 + (σ:ℂ) * t^L = 0 := by
    rw [ht]
    rcases hs with rfl|rfl <;> norm_num
  rw [transformed,eval₂_sub,eval₂_mul,eval₂_X,eval₂_pow,eval₂_add,eval₂_one,
    eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,eval₂_C]
  change t * (1 + (σ:ℂ) * t^L)^E - ((Q:ℤ):ℂ) = _
  rw [hz,zero_pow he.ne',mul_zero,zero_sub,Int.cast_natCast]

lemma signedU_eval (A B : ℤ[X]) {t : ℂ} (ht : t ^ L = -(σ:ℂ)) :
    (signedU L σ A B).eval₂ (Int.castRingHom ℂ) t =
      (-(A.coeff 0:ℂ)) * A.reverse.eval₂ (Int.castRingHom ℂ) t *
        B.eval₂ (Int.castRingHom ℂ) t := by
  have hu := congrArg (eval₂ (Int.castRingHom ℂ) t)
    (modByMonic_add_div (C (-A.coeff 0) * A.reverse * B) (X ^ L + C σ))
  simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,Int.coe_castRingHom,
    Int.cast_neg,ht,neg_add_cancel,zero_mul,add_zero] at hu
  exact hu

variable [NeZero L]

lemma signedU_degree (L : ℕ) [NeZero L] (σ : ℤ) (A B : ℤ[X]) :
    (signedU L σ A B).natDegree < L := by
  have hn : (X ^ L + C σ : ℤ[X]) ≠ 1 := by
    intro h
    exact NeZero.ne L (by simpa only [natDegree_X_pow_add_C,natDegree_one] using congrArg natDegree h)
  simpa only [signedU,natDegree_X_pow_add_C] using natDegree_modByMonic_lt (C (-A.coeff 0) * A.reverse * B)
    (monic_X_pow_add_C σ (NeZero.ne L)) hn

lemma norm_signed_root (hs : σ = 1 ∨ σ = -1) {t : ℂ} (ht : t ^ L = -(σ:ℂ)) :
    ‖t‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg t) zero_le_one (NeZero.ne L)).mp
  rw [← norm_pow,ht,one_pow]
  rcases hs with rfl|rfl <;> norm_num

theorem signedU_modulus (hs : σ = 1 ∨ σ = -1) (he : 0 < E)
    (hf : A * B = transformed L E Q σ) (ha : A.coeff 0 = 1 ∨ A.coeff 0 = -1)
    (t : ℂ) (ht : t ^ L = -(σ:ℂ)) :
    ‖(signedU L σ A B).eval₂ (Int.castRingHom ℂ) t‖ = (Q:ℝ) := by
  have hε : ‖(A.coeff 0:ℂ)‖ = 1 := by
    rcases ha with h|h <;> rw [h] <;> norm_num
  rw [signedU_eval A B ht,norm_mul,norm_mul,norm_neg,hε,one_mul,
    norm_eval_reverse A (norm_signed_root hs ht),← norm_mul,← eval₂_mul,hf,
    transformed_eval hs he ht,norm_neg,Complex.norm_natCast]

theorem signedU_flat (hs : σ = 1 ∨ σ = -1) (he : 0 < E) (hq : 0 < Q)
    (hf : A * B = transformed L E Q σ) (ha : A.coeff 0 = 1 ∨ A.coeff 0 = -1) :
    let U := signedU L σ A B
    U ≠ 0 ∧ ∃ ξ : ℂ, ξ ^ L = -(σ:ℂ) ∧ ‖ξ‖ = 1 ∧
      flat (supportLabels L U) (autocorr (twist ξ U)) ((Q^2:ℕ):ℂ) := by
  intro U
  obtain ⟨ξ,hξ⟩ := IsAlgClosed.exists_pow_nat_eq (-(σ:ℂ)) (NeZero.pos L)
  have h := signedU_modulus hs he hf ha
  refine ⟨?_,ξ,hξ,norm_signed_root hs hξ,twist_flat hξ h⟩
  intro hu
  have hz : ‖U.eval₂ (Int.castRingHom ℂ) ξ‖ = (Q:ℝ) := h ξ hξ
  rw [hu,eval₂_zero,norm_zero] at hz
  exact (show (0:ℝ) < Q by exact_mod_cast hq).ne hz

#print axioms signedU_modulus
#print axioms signedU_flat
end Trinomial.LabelSupport
