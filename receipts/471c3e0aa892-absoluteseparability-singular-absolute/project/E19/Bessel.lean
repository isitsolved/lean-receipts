import E19.TestForm

/-!
# Bessel bounds in the three antisymmetric directions
-/
noncomputable section
namespace E19.Test
open Matrix Frames Factors RankOne
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

theorem nonnegative (x : Sites → ℂ) (i j : Three) : 0 ≤ minus x i j :=
  div_nonneg (Complex.normSq_nonneg _) (by norm_num)

theorem one_bound (x : Sites → ℂ) (i j : Three) :
    minus x i j ≤ Complex.normSq (x (i,j)) + Complex.normSq (x (j,i)) := by
  have hp := Complex.normSq_nonneg (x (i,j)+x (j,i))
  unfold minus
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im] at hp ⊢
  linarith

theorem total {x : Sites → ℂ} (h : star x ⬝ᵥ x = 1) :
    minus x 0 1 + minus x 0 2 + minus x 1 2 ≤ 1 := by
  rw [dot_weight, Complex.ofReal_eq_one] at h
  simp [weight, Fintype.sum_prod_type, Fin.sum_univ_succ] at h
  linarith only [h, one_bound x 0 1, one_bound x 0 2, one_bound x 1 2,
    Complex.normSq_nonneg (x (0,0)), Complex.normSq_nonneg (x (1,1)),
    Complex.normSq_nonneg (x (2,2))]

theorem residual {n : Type} [Fintype n] [DecidableEq n] {x y : n → ℂ}
    (h : OrthoPair x y) : ((1 : Mat n) - (outer x x + outer y y)).PosSemidef := by
  let V := cols x y
  have hv : Vᴴ * V = 1 := h.gram
  have he : (1 - V*Vᴴ)ᴴ * (1 - V*Vᴴ) = (1 - V*Vᴴ) := by
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hv, sub_self, sub_zero]
  have hp := Matrix.posSemidef_conjTranspose_mul_self (1 - V*Vᴴ)
  rw [he] at hp
  rw [← cols_mul]
  exact hp

theorem overlap {n : Type} [Fintype n] (x z : n → ℂ) :
    star z ⬝ᵥ (outer x x *ᵥ z) = (Complex.normSq (star z ⬝ᵥ x) : ℂ) := by
  rw [outer_apply_vec, dotProduct_smul, smul_eq_mul, Complex.normSq_eq_conj_mul_self,
    star_dotProduct x z]
  rfl

theorem bessel {n : Type} [Fintype n] [DecidableEq n] {x y : n → ℂ}
    (h : OrthoPair x y) (z : n → ℂ) :
    Complex.normSq (star z ⬝ᵥ x) + Complex.normSq (star z ⬝ᵥ y) ≤ weight z := by
  have he := (residual h).dotProduct_mulVec_nonneg z
  rw [sub_mulVec, add_mulVec, one_mulVec, dotProduct_sub, dotProduct_add,
    dot_weight, overlap, overlap, ← Complex.ofReal_add, ← Complex.ofReal_sub] at he
  exact sub_nonneg.mp (Complex.zero_le_real.mp he)

theorem pair_bound {x y : Sites → ℂ} (h : OrthoPair x y) (i j : Three) (hne : i ≠ j) :
    minus x i j + minus y i j ≤ 1 := by
  let z := basisVec (i,j) - basisVec (j,i)
  have hz (v : Sites → ℂ) : star z ⬝ᵥ v = v (i,j) - v (j,i) := by
    simp [z, star_sub, basisVec, sub_dotProduct, Pi.star_single, single_dotProduct]
  have hnorm : weight z = 2 := by
    apply Complex.ofReal_injective
    rw [← dot_weight, hz]
    norm_num [z, basisVec, hne, Ne.symm hne]
  have he := bessel h z
  rw [hz, hz, hnorm] at he
  unfold minus
  linarith only [he]

end E19.Test
