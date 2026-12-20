import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination

/-!
# A singular factor without changing the perturbation

A and B are the square coefficient matrices of two (possibly weighted)
pure states. Rotate the pair to obtain a nonzero left null vector for
the first factor, preserving every entry of the joint operator.
-/
noncomputable section
namespace E19.Pencil
open Matrix
open scoped ComplexConjugate

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]

theorem root (A B : Matrix n n ℂ) (hB : B.det ≠ 0) :
    ∃ z : ℂ, (z • B - A).det = 0 := by
  let M := A * B⁻¹
  have hd : M.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim]
    exact_mod_cast (Fintype.card_pos (α := n)).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root M.charpoly hd
  have he : (Matrix.scalar n z - M).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hz
  have hscalar : Matrix.scalar n z = z • (1 : Matrix n n ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hid : z • B - A = (Matrix.scalar n z - M) * B := by
    unfold M
    rw [hscalar, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB), Matrix.mul_one]
  exact ⟨z, by rw [hid, Matrix.det_mul, he, zero_mul]⟩

private theorem normalize (z : ℂ) :
    ∃ c : ℂ, c * conj c * (1+z*conj z) = 1 := by
  let r := Real.sqrt (1 + Complex.normSq z)
  have hp : 0 < 1 + Complex.normSq z := by linarith [Complex.normSq_nonneg z]
  have hr : r^2 = 1 + Complex.normSq z := Real.sq_sqrt hp.le
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  refine ⟨(r : ℂ)⁻¹, ?_⟩
  have ha : (1:ℂ) + z * conj z = (r:ℂ)^2 := by
    rw [Complex.mul_conj]
    exact_mod_cast hr.symm
  rw [ha, map_inv₀, Complex.conj_ofReal]
  field_simp

private theorem cancel (z c a b x y : ℂ) (hc : c * conj c * (1+z*conj z) = 1) :
    (c*(z*b-a)) * conj (c*(z*y-x)) +
    (c*(conj z*a+b)) * conj (c*(conj z*x+y)) = a * conj x + b * conj y := by
  simp only [map_mul, map_add, map_sub, starRingEnd_self_apply]
  linear_combination (a * conj x + b * conj y) * hc

def joint (A B : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  Matrix.of fun i j => A i.1 i.2 * conj (A j.1 j.2) + B i.1 i.2 * conj (B j.1 j.2)

theorem factor (A B : Matrix n n ℂ) :
    ∃ U V : Matrix n n ℂ, joint U V = joint A B ∧ U.det = 0 := by
  by_cases hB : B.det = 0
  · refine ⟨B, A, ?_, hB⟩
    ext i j
    exact add_comm _ _
  obtain ⟨z, hz⟩ := root A B hB
  obtain ⟨c, hc⟩ := normalize z
  refine ⟨c • (z • B - A), c • (conj z • A + B), ?_, ?_⟩
  · ext i j
    simp only [joint, of_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    exact cancel z c _ _ _ _ hc
  · rw [Matrix.det_smul, hz, mul_zero]

theorem left_null (A B : Matrix n n ℂ) :
    ∃ (U V : Matrix n n ℂ) (x : n → ℂ),
      joint U V = joint A B ∧ x ≠ 0 ∧ x ᵥ* U = 0 := by
  obtain ⟨U,V,h,hU⟩ := factor A B
  obtain ⟨x,hx,he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hU
  exact ⟨U,V,x,h,hx,he⟩

end E19.Pencil
