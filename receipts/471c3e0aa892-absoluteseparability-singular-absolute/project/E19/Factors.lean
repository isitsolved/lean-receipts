import E19.Pencil
import E19.FirstPair
import E19.LastPair

/-!
# Two-column factorizations and their row slices
-/
noncomputable section
namespace E19.Factors
open Matrix Frames Pencil
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {n : Type}

def flat (A : Mat n) : n × n → ℂ := fun p => A p.1 p.2

def shape (x : n × n → ℂ) : Mat n := Matrix.of fun i j => x (i,j)

@[simp] theorem flat_shape (x : n × n → ℂ) : flat (shape x) = x := rfl

@[simp] theorem shape_flat (A : Mat n) : shape (flat A) = A := rfl

def cols (x y : n → ℂ) : Matrix n Two ℂ :=
  Matrix.of fun i j => if j = 0 then x i else y i

theorem cols_mul (x y z w : n → ℂ) :
    cols x y * (cols z w)ᴴ = outer x z + outer y w := by
  ext i j
  simp [cols, Matrix.mul_apply, Fin.sum_univ_two]

theorem joint_outer (A B : Mat n) :
    Pencil.joint A B = outer (flat A) (flat A) + outer (flat B) (flat B) := rfl

theorem joint_cols (A B : Mat n) :
    Pencil.joint A B = cols (flat A) (flat B) * (cols (flat A) (flat B))ᴴ := by
  rw [cols_mul, joint_outer]

@[simp] theorem part_joint (A B : Mat n) (i j : n) :
    part (Pencil.joint A B) i j = outer (A i) (A j) + outer (B i) (B j) := rfl

theorem last_weight [Fintype n] (x y : n → ℂ) :
    (((cols x y)ᴴ * cols x y) 1 1).re = weight y := by
  simp [Matrix.mul_apply, cols, Complex.re_sum, weight,
    ← Complex.normSq_eq_conj_mul_self]

@[simp] theorem outer_zero (x : n → ℂ) : outer 0 x = 0 := by
  ext i j
  simp

@[simp] theorem outer_zero' (x : n → ℂ) : outer x 0 = 0 := by
  ext i j
  simp

theorem outer_scale (x y : n → ℂ) (a b : ℝ) :
    outer (a • x) (b • y) = (a*b) • outer x y := by
  ext i j
  simp [Complex.real_smul]
  ring

theorem outer_square (x : n → ℂ) (a : ℝ) :
    outer (a • x) (a • x) = a^2 • outer x x := by
  rw [outer_scale, pow_two]

structure Arranged (A B : Mat Three) (a : ℝ) : Prop where
  zero : A 0 = 0
  first : B 0 = a • basisVec 0
  support : ∀ i, i ≠ 0 → ∀ j, j ≠ 0 → j ≠ i → B i j = 0

def slice (A B : Mat Three) (i : Three) := cols (A i) (B i)

theorem gram_rows (A B : Mat Three) :
    let V := cols (flat A) (flat B)
    Vᴴ*V = (slice A B 1)ᴴ * slice A B 1 + (slice A B 2)ᴴ * slice A B 2 +
      (slice A B 0)ᴴ * slice A B 0 := by
  dsimp only
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply,
    cols, slice, Matrix.of_apply, flat]
  rw [Fin.sum_univ_succ, Fin.sum_univ_two]
  simp
  abel

theorem initial_gram (a : ℝ) :
    let V := cols (0 : Three → ℂ) (a • basisVec 0)
    Vᴴ*V = single 1 1 ((a^2 : ℝ) : ℂ) := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cols, Matrix.mul_apply, basisVec, Fin.sum_univ_succ, Complex.real_smul, pow_two]

theorem Arranged.moments {A B : Mat Three} {a s t : ℝ} (h : Arranged A B a)
    (hm : Moments (Pencil.joint A B) s t) :
    Moments ((slice A B 1)ᴴ * slice A B 1 + (slice A B 2)ᴴ * slice A B 2 +
      single 1 1 ((a^2 : ℝ) : ℂ)) s t := by
  rw [joint_cols, moments_gram, gram_rows] at hm
  simpa only [slice, h.zero, h.first, initial_gram] using hm

end E19.Factors
