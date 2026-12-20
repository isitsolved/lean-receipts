import E19.Cone
import E19.Frames
import Mathlib.Tactic.FinCases

/-!
# Block notation for sums of product operators

The index of the first subsystem labels blocks. Embeddings below are
rectangular, so a separable block can be used on any two levels.
-/
noncomputable section
namespace E19
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

abbrev Mat (n : Type) := Matrix n n ℂ
abbrev Two := Fin 2
abbrev Three := Fin 3

variable {m n k : Type}

/-- The outer product `|x⟩⟨y|`. -/
def outer (x y : n → ℂ) : Mat n := vecMulVec x (star y)

@[simp] theorem outer_apply (x y : n → ℂ) (i j : n) :
    outer x y i j = x i * conj (y j) := rfl

@[simp] theorem outer_adj (x y : n → ℂ) : (outer x y)ᴴ = outer y x := by
  simp [outer, conjTranspose_vecMulVec]

theorem outer_pos [Finite n] (x : n → ℂ) : (outer x x).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star x

theorem map_outer [Fintype n] (M : Matrix m n ℂ) (x y : n → ℂ) :
    M * outer x y * Mᴴ = outer (M *ᵥ x) (M *ᵥ y) := by
  simp [outer, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, star_mulVec]

section Coordinates
variable [DecidableEq m]

def basisVec (i : m) : m → ℂ := Pi.single i 1

def atom (i j : m) : Mat m := single i j 1

theorem outer_basis (i j : m) : outer (basisVec i) (basisVec j) = atom i j := by
  ext a b
  by_cases h : i = a <;> by_cases l : j = b <;>
    simp [atom, basisVec, Ne.symm, *]

theorem atom_pos [Finite m] (i : m) : (atom i i).PosSemidef :=
  outer_basis i i ▸ outer_pos (basisVec i)

@[simp] theorem atom_adj (i j : m) : (atom i j)ᴴ = atom j i := by
  simp [atom]

/-- Include two coordinates into the chosen levels. -/
def incl (i j : m) : Matrix m Two ℂ :=
  Matrix.of fun a b => if b = 0 then basisVec i a else basisVec j a

@[simp] theorem incl_zero (i j : m) : incl i j *ᵥ basisVec 0 = basisVec i := by
  rw [basisVec, mulVec_single_one]
  funext a
  simp [incl]

@[simp] theorem incl_one (i j : m) : incl i j *ᵥ basisVec 1 = basisVec j := by
  rw [basisVec, mulVec_single_one]
  funext a
  simp [incl]

theorem incl_mul (i j : m) (v : Two → ℂ) (a : m) :
    (incl i j *ᵥ v) a = basisVec i a * v 0 + basisVec j a * v 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two, incl]

omit [DecidableEq m] in
theorem map_atom [DecidableEq k] [Fintype k] (M : Matrix m k ℂ) (a b : k) :
    M * atom a b * Mᴴ = outer (M *ᵥ basisVec a) (M *ᵥ basisVec b) := by
  rw [← outer_basis, map_outer]

/-- The four nonzero blocks on a pair of levels. -/
def block (i j : m) (A B D : Mat n) : Joint m n :=
  atom i i ⊗ₖ A + atom i j ⊗ₖ B + atom j i ⊗ₖ Bᴴ + atom j j ⊗ₖ D

theorem block_map [Fintype m] [Fintype k] [Fintype n] (i j : m) (V : Matrix n k ℂ)
    {A B D : Mat k} (h : Separable (block (0 : Two) 1 A B D)) :
    Separable (block i j (V*A*Vᴴ) (V*B*Vᴴ) (V*D*Vᴴ)) := by
  have hs := h.map (incl i j) V
  simp only [block, Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, map_atom, incl_zero, incl_one, outer_basis] at hs
  simpa only [block, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc] using hs

theorem block_add (i j : m) (A B D A' B' D' : Mat n) :
    block i j A B D + block i j A' B' D' =
      block i j (A + A') (B + B') (D + D') := by
  simp only [block, conjTranspose_add, kronecker_add]
  abel

theorem block_scale (i j : m) (A B D : Mat n) (r : ℝ) :
    r • block i j A B D = block i j (r • A) (r • B) (r • D) := by
  simp [block, smul_add, kronecker_smul]

theorem block_extra [Finite m] (i j : m) {A B D R : Mat n}
    (h : Separable (block i j A B D)) (hr : R.PosSemidef) :
    Separable (block i j A B (D+R)) := by
  simpa only [block, kronecker_add, add_assoc] using h.add (separable_product (atom_pos j) hr)

end Coordinates

/-- Extract one matrix block on the second subsystem. -/
def part (X : Joint m n) (a b : m) : Mat n := X.submatrix (a, ·) (b, ·)

theorem part_ext {X Y : Joint m n} (h : ∀ a b, part X a b = part Y a b) : X = Y := by
  ext ⟨a,i⟩ ⟨b,j⟩
  exact congrArg (fun M : Mat n => M i j) (h a b)

@[simp] theorem part_add (X Y : Joint m n) (a b : m) :
    part (X+Y) a b = part X a b + part Y a b := rfl

@[simp] theorem part_smul (X : Joint m n) (r : ℝ) (a b : m) :
    part (r • X) a b = r • part X a b := rfl

@[simp] theorem part_one [DecidableEq m] [DecidableEq n] (a b : m) :
    part (1 : Joint m n) a b = if a = b then 1 else 0 := by
  ext i j
  by_cases h : a = b <;> simp [part, Matrix.one_apply, h]

@[simp] theorem part_atom [DecidableEq m] (a b i j : m) (X : Mat n) :
    part (atom i j ⊗ₖ X) a b = if i = a ∧ j = b then X else 0 := by
  ext x y
  by_cases h : i = a ∧ j = b <;> simp [part, atom, h]

end E19
