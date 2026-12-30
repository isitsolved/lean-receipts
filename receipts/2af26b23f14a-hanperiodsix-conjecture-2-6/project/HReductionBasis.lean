import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Logic.Equiv.Fin.Basic

/-! The determinant of a moment matrix is unchanged in a monic graded basis. -/
namespace Han
open Matrix Polynomial
noncomputable section

private theorem mono_expand {n : ℕ} (p : ℤ[X]) (hp : p.natDegree < n) :
    p = ∑ i : Fin n, p.coeff i.val • (X ^ i.val : ℤ[X]) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i • (X ^ i : ℤ[X]))]
  simpa only [Polynomial.smul_eq_C_mul] using
    p.as_sum_range_C_mul_X_pow' hp

private theorem mono_mul_inner {n : ℕ} (L : ℤ[X] →ₗ[ℤ] ℤ) (p q : ℤ[X])
    (hp : p.natDegree < n) :
    L (p * q) = ∑ i : Fin n, p.coeff i.val * L (X ^ i.val * q) := by
  conv_lhs => rw [mono_expand p hp]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]

private theorem basis_det_fin {n : ℕ} (L : ℤ[X] →ₗ[ℤ] ℤ) (u : Fin n → ℤ[X])
    (hm : ∀ i, (u i).Monic) (hd : ∀ i, (u i).natDegree = i.val) :
    (Matrix.of fun i j : Fin n => L (u i * u j)).det =
      (Matrix.of fun i j : Fin n => L (X ^ (i.val + j.val))).det := by
  let K := Matrix.of fun i j : Fin n => (u i).coeff j.val
  let M := Matrix.of fun i j : Fin n => L (X ^ (i.val + j.val))
  have hdeg (i : Fin n) : (u i).natDegree < n := (hd i).trans_lt i.isLt
  have htri : K.BlockTriangular OrderDual.toDual := by
    intro i j h
    exact coeff_eq_zero_of_natDegree_lt ((hd i).trans_lt (show i.val < j.val from h))
  have hdet : K.det = 1 := by
    rw [det_of_lowerTriangular K htri]
    apply Finset.prod_eq_one
    intro i _
    change (u i).coeff i.val = 1
    rw [← hd i]
    exact hm i
  have factor : (Matrix.of fun i j : Fin n => L (u i * u j)) = K * (M * Kᵀ) := by
    ext i j
    rw [of_apply, mono_mul_inner _ _ _ (hdeg i), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    change _ = (u i).coeff k.val * _
    congr 1
    rw [mul_comm, mono_mul_inner _ _ _ (hdeg j), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    change _ = L (X ^ (k.val + l.val)) * (u j).coeff l.val
    rw [mul_comm, pow_add, mul_comm (X ^ k.val)]
  rw [factor, det_mul, det_mul, det_transpose, hdet, one_mul, mul_one]

theorem basis_det {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ℤ[X] →ₗ[ℤ] ℤ)
    (r : ι ≃ Fin n) (u : ι → ℤ[X]) (hm : ∀ i, (u i).Monic)
    (hd : ∀ i, (u i).natDegree = (r i).val) :
    (Matrix.of fun i j : ι => L (u i * u j)).det =
      (Matrix.of fun i j : Fin n => L (X ^ (i.val + j.val))).det := by
  rw [← det_submatrix_equiv_self r.symm]
  exact basis_det_fin L (fun i => u (r.symm i)) (fun i => hm _) fun i => by
    rw [hd, r.apply_symm_apply]

end
end Han
