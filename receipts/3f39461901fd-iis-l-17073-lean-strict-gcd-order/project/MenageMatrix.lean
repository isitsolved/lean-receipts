import MenageWords
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Trace

open Polynomial
open scoped Polynomial
namespace Menage

noncomputable def transMatrix : Matrix State State ℤ[X] := transition

private theorem cubic : transMatrix^3 = (X-2 : ℤ[X]) • transMatrix^2 - transMatrix := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, transMatrix, transition] <;> ring

private theorem trace_one : transMatrix.trace=(X-2 : ℤ[X]) := by
  simp [Matrix.trace,Matrix.diag,Fin.sum_univ_three,transMatrix,transition]; ring

private theorem trace_two : (transMatrix^2).trace = (X-2 : ℤ[X])^2-2 := by
  simp [Matrix.trace,Matrix.diag,pow_two,Matrix.mul_apply,Fin.sum_univ_three,transMatrix,transition]; ring

private theorem recurrence (k : ℕ) : (transMatrix^(k+3)).trace =
    (X-2 : ℤ[X])*(transMatrix^(k+2)).trace - (transMatrix^(k+1)).trace := by
  have e : transMatrix^(k+3) = transMatrix^3 * transMatrix^k := by rw [←pow_add]; congr 1; omega
  rw [e,cubic,sub_mul,smul_mul_assoc,←pow_add,←pow_succ',Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  rw [Nat.add_comm 2 k]

theorem trace_cyc {m : ℕ} (hm : 0 < m) :
    (transMatrix^m).trace = (Polynomial.Chebyshev.C ℤ (m:ℤ)).comp (X-2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  clear hm
  induction n using Nat.twoStepInduction with
  | zero => simp [trace_one]
  | one => norm_num [trace_two,Chebyshev.C_two]
  | more n h₀ h₁ =>
    change (transMatrix^(n+3)).trace = (Chebyshev.C ℤ ((n+3:ℕ):ℤ)).comp (X-2)
    change (transMatrix^(n+1)).trace = (Chebyshev.C ℤ ((n+1:ℕ):ℤ)).comp (X-2) at h₀
    change (transMatrix^(n+2)).trace = (Chebyshev.C ℤ ((n+2:ℕ):ℤ)).comp (X-2) at h₁
    rw [recurrence,h₁,h₀]
    push_cast
    conv_rhs => rw [show (n:ℤ)+3 = ((n:ℤ)+1)+2 by ring, Chebyshev.C_add_two, sub_comp,mul_comp,X_comp]
    rw [show (n:ℤ)+1+1=(n:ℤ)+2 by ring]

#print axioms trace_cyc
end Menage
