import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! An integer block determinant identity without invertibility assumptions. -/
namespace Han
open Matrix

theorem block_adj_det {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℤ) (B : Matrix m n ℤ) (C : Matrix n m ℤ) (D : Matrix n n ℤ) :
    A.det ^ Fintype.card n * (Matrix.fromBlocks A B C D).det =
      A.det * (A.det • D - C * A.adjugate * B).det := by
  let T := fromBlocks (1 : Matrix m m ℤ) (0 : Matrix m n ℤ)
    (-(C * A.adjugate)) (A.det • (1 : Matrix n n ℤ))
  have ht : T.det = A.det ^ Fintype.card n := by
    unfold T
    rw [det_fromBlocks_zero₁₂, det_smul, det_one, det_one, one_mul, mul_one]
  have hp : T * fromBlocks A B C D =
      fromBlocks A B 0 (A.det • D - C * A.adjugate * B) := by
    unfold T
    rw [fromBlocks_multiply, Matrix.one_mul, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero,
      Matrix.neg_mul, Matrix.mul_assoc C, adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul, neg_add_cancel, Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul,
      sub_eq_add_neg, add_comm (A.det • D)]
  rw [← ht, ← det_mul, hp, det_fromBlocks_zero₂₁]

end Han
