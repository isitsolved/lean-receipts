import SupportGroup8Order
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! §7. The signed cyclic quotient Y^L = -σ becomes ordinary cyclic
convolution after twisting its coefficients by a complex L-th root of -σ. -/
noncomputable section
namespace Trinomial.LabelSupport
open Finset Polynomial
open scoped ComplexConjugate Classical

theorem flat_of_modulus {I G : Type} [Fintype I] [AddCommGroup G] [Fintype G]
    {g : I → G} {x : I → ℂ} {w : ℝ}
    (h : ∀ χ : AddChar G ℂ, ‖∑ i, x i * χ (g i)‖ ^ 2 = w) :
    flat g (autocorr x) (w:ℂ) := by
  intro z
  have ht (χ : AddChar G ℂ) :
      (∑ i, ∑ j, autocorr x i j * χ (g i - g j - z)) = (w:ℂ) * χ (-z) := by
    rw [← h χ,Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,sum_mul]
    apply sum_congr rfl
    intro j _
    rw [sub_eq_add_neg _ z,AddChar.map_add_eq_mul,AddChar.map_sub_eq_div,div_eq_mul_inv,
      AddChar.inv_apply_eq_conj,map_mul,autocorr]
    ring
  have H := sum_congr (s₁:=univ) rfl (fun χ _ => ht χ)
  rw [← mul_sum,AddChar.sum_apply_eq_ite,sum_comm] at H
  simp only [neg_eq_zero] at H
  have hs (i : I) :
      (∑ χ : AddChar G ℂ, ∑ j, autocorr x i j * χ (g i - g j - z)) =
      (∑ j, if g i - g j = z then autocorr x i j else 0) * (Fintype.card G:ℂ) := by
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum,AddChar.sum_apply_eq_ite,sub_eq_zero]
    split <;> simp
  simp_rw [hs] at H
  rw [← sum_mul] at H
  apply mul_right_cancel₀ (show (Fintype.card G:ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  rw [H]
  split <;> simp

variable {L Q : ℕ} [NeZero L] {U : ℤ[X]} {ξ : ℂ}

def supportLabels (L : ℕ) (U : ℤ[X]) (i : U.support) : ZMod L := (i.val : ZMod L)
def twist (ξ : ℂ) (U : ℤ[X]) (i : U.support) : ℂ := (U.coeff i.val : ℂ) * ξ^i.val
def coeffWeight (U : ℤ[X]) (i : U.support) : ℕ := (U.coeff i.val).natAbs ^ 2

omit [NeZero L] in
lemma labels_inj (hU : U.natDegree < L) : Function.Injective (supportLabels L U) := by
  intro a b h
  apply Subtype.ext
  have ha := lt_of_le_of_lt (le_natDegree_of_mem_supp _ a.property) hU
  have hb := lt_of_le_of_lt (le_natDegree_of_mem_supp _ b.property) hU
  simpa only [supportLabels,ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb]
    using congrArg ZMod.val h

lemma coeffWeight_pos (U : ℤ[X]) (i : U.support) : 0 < coeffWeight U i :=
  pow_pos (Int.natAbs_pos.mpr (mem_support_iff.mp i.property)) _

lemma twist_norm (hξ : ‖ξ‖ = 1) (U : ℤ[X]) (i : U.support) :
    ‖twist ξ U i‖^2 = (coeffWeight U i:ℝ) := by
  simp [twist,coeffWeight,norm_pow,hξ,Complex.norm_intCast]

omit [NeZero L] in
theorem twist_evaluation (ξ : ℂ) (U : ℤ[X]) (χ : AddChar (ZMod L) ℂ) :
    (∑ i, twist ξ U i * χ (supportLabels L U i)) =
      U.eval₂ (Int.castRingHom ℂ) (ξ * χ 1) := by
  rw [eval₂_eq_sum,Polynomial.sum_def,← Finset.sum_attach U.support]
  apply sum_congr (show (univ : Finset U.support) = U.support.attach by rfl)
  intro i _
  have hc : χ (supportLabels L U i) = χ 1 ^ i.val := by
    simpa [supportLabels] using χ.map_nsmul_eq_pow i.val 1
  rw [hc,twist,mul_pow,mul_assoc]
  rfl

theorem twist_flat {z : ℂ} (hξ : ξ^L = z)
    (hU : ∀ t : ℂ, t^L = z → ‖U.eval₂ (Int.castRingHom ℂ) t‖ = (Q:ℝ)) :
    flat (supportLabels L U) (autocorr (twist ξ U)) ((Q^2:ℕ):ℂ) := by
  suffices flat (supportLabels L U) (autocorr (twist ξ U)) (((Q:ℝ)^2:ℝ):ℂ) by
    simpa using this
  apply flat_of_modulus
  intro χ
  have hc : χ 1 ^ L = 1 := by
    rw [← χ.map_nsmul_eq_pow]
    simp
  rw [twist_evaluation,hU _ (by rw [mul_pow,hξ,hc,mul_one])]

#print axioms flat_of_modulus
#print axioms twist_flat
end Trinomial.LabelSupport
