import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import E19.Bounds

/-!
# Matrix identities behind the compression estimates

A and B are the two lower slices of a factorization of the perturbation.
No dimension or rank assumption is needed for these estimates.
-/
namespace E19.Gram
open Matrix
open scoped ComplexConjugate

variable {n k : Type} [Fintype n] [Fintype k]

theorem entry (D : Matrix n k ℂ) (i : n) (j : k) :
    (D i j).re^2 ≤ (trace (Dᴴ * D)).re := by
  have h (a : k) (b : n) : (Dᴴ a b * D b a).re = Complex.normSq (D b a) := by
    rw [conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    simp
  have he : (trace (Dᴴ * D)).re = ∑ a, ∑ b, Complex.normSq (D b a) := by
    simp only [trace, diag_apply, mul_apply, Complex.re_sum, h]
  rw [he]
  have hi : Complex.normSq (D i j) ≤ ∑ b, Complex.normSq (D b j) :=
    Finset.single_le_sum (f := fun b => Complex.normSq (D b j))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  have hj : (∑ b, Complex.normSq (D b j)) ≤ ∑ a, ∑ b, Complex.normSq (D b a) :=
    Finset.single_le_sum (f := fun a => ∑ b, Complex.normSq (D b a))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
  apply le_trans _ (hi.trans hj)
  rw [Complex.normSq_apply]
  nlinarith only [sq_nonneg (D i j).im]

theorem polarization (M N : Matrix k k ℂ) :
    (trace ((M+N)*(M+N))).re =
      (trace ((M-N)*(M-N))).re + 4 * (trace (M*N)).re := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    trace_add, trace_sub, trace_mul_comm N M, Complex.add_re, Complex.sub_re]
  ring

theorem cross (A B : Matrix n k ℂ) :
    trace ((A*Bᴴ)ᴴ*(A*Bᴴ)) = trace ((Aᴴ*A)*(Bᴴ*B)) := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc B Aᴴ, trace_mul_comm B]
  simp only [Matrix.mul_assoc]

theorem frobenius (A B : Matrix n k ℂ) (j : k) :
    4 * (trace ((A*Bᴴ)ᴴ*(A*Bᴴ))).re ≤
      (trace ((Aᴴ*A + Bᴴ*B)*(Aᴴ*A + Bᴴ*B))).re -
      (((Aᴴ*A) j j).re - ((Bᴴ*B) j j).re)^2 := by
  have h := entry (Aᴴ*A - Bᴴ*B) j j
  have hh : (Aᴴ*A - Bᴴ*B)ᴴ = Aᴴ*A - Bᴴ*B := by simp
  rw [hh, Matrix.sub_apply, Complex.sub_re] at h
  rw [cross, polarization]
  linarith only [h]

variable [DecidableEq k]

theorem first_moment (M : Matrix k k ℂ) (j : k) (p : ℝ) :
    (trace (M + single j j (p : ℂ))).re = p + (trace M).re := by
  rw [trace_add, trace_single_eq_same, Complex.add_re, Complex.ofReal_re, add_comm]

theorem second_moment (M : Matrix k k ℂ) (j : k) (p : ℝ) :
    (trace ((M + single j j (p : ℂ)) * (M + single j j (p : ℂ)))).re =
      p^2 + 2*p*(M j j).re + (trace (M*M)).re := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add,
      trace_mul_comm M (single j j (p : ℂ)), trace_single_mul, trace_single_mul]
  simp [Matrix.single, smul_eq_mul]
  ring

end E19.Gram
