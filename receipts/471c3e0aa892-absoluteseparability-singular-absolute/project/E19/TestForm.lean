import E19.Projections

/-!
# Partial transpose against a Schmidt-diagonal vector

Each off-diagonal pair contributes the difference of a symmetric and
an antisymmetric square. The formulas apply without dividing by the norm
of the test vector.
-/
noncomputable section
namespace E19.Test
open Matrix Frames Factors RankOne
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

def mass (d : Three → ℝ) : ℝ := d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2

def minus (x : Sites → ℂ) (i j : Three) : ℝ := Complex.normSq (x (i,j)-x (j,i))/2

def plus (x : Sites → ℂ) (i j : Three) : ℝ := Complex.normSq (x (i,j)+x (j,i))/2

def value (d : Three → ℝ) (x : Sites → ℂ) : ℝ :=
  d 0 ^ 2 * Complex.normSq (x (0,0)) +
  d 1 ^ 2 * Complex.normSq (x (1,1)) +
  d 2 ^ 2 * Complex.normSq (x (2,2)) +
  d 0 * d 1 * (plus x 0 1 - minus x 0 1) +
  d 0 * d 2 * (plus x 0 2 - minus x 0 2) +
  d 1 * d 2 * (plus x 1 2 - minus x 1 2)

theorem pair_cast (x : Sites → ℂ) (i j : Three) :
    ((plus x i j - minus x i j : ℝ) : ℂ) =
      x (i,j) * conj (x (j,i)) + x (j,i) * conj (x (i,j)) := by
  simp [plus, minus, Complex.normSq_eq_conj_mul_self]
  ring

theorem pt_eval (d : Three → ℝ) (x : Sites → ℂ) :
    star (ket d) ⬝ᵥ (pt (outer x x) *ᵥ ket d) = (value d x : ℂ) := by
  have he : star (ket d) ⬝ᵥ (pt (outer x x) *ᵥ ket d) =
      ∑ i, (d i : ℂ) * ∑ j, (x (i,j) * conj (x (j,i))) * (d j : ℂ) := by
    simp [dotProduct, mulVec, Fintype.sum_prod_type, ket, flat, diagonal_apply,
      pt, mul_ite, apply_ite (starRingEnd ℂ), ite_mul]
  rw [he]
  simp only [value, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    pair_cast, Complex.normSq_eq_conj_mul_self, Fin.sum_univ_succ, Fin.succ_zero_eq_one]
  simp
  ring

theorem ket_mass (d : Three → ℝ) : star (ket d) ⬝ᵥ ket d = (mass d : ℂ) := by
  rw [dot_weight]
  simp [weight, mass, Fintype.sum_prod_type, ket, flat, Fin.sum_univ_succ, add_assoc, pow_two]

theorem pt_add {m n : Type} (X Y : Joint m n) : pt (X+Y) = pt X + pt Y := rfl

theorem pt_smul {m n : Type} (a : ℝ) (X : Joint m n) : pt (a • X) = a • pt X := rfl

theorem pt_one {m n : Type} [DecidableEq m] [DecidableEq n] :
    pt (1 : Joint m n) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [pt, Matrix.one_apply, eq_comm]

theorem test_form (x y : Sites → ℂ) (s t : ℝ) (d : Three → ℝ) :
    star (ket d) ⬝ᵥ (pt (1 + spikes x y s t) *ᵥ ket d) =
      ((mass d + (s * value d x + t * value d y) : ℝ) : ℂ) := by
  simp only [spikes, pt_add, pt_smul, pt_one, add_mulVec, one_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, ket_mass, pt_eval, Complex.real_smul,
    Complex.ofReal_add, Complex.ofReal_mul]

end E19.Test
