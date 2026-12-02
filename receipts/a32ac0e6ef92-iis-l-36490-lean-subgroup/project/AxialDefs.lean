import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

namespace Axial
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev Vec (n : ℕ) := Fin n → ℚ

def Integral (r : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = r
def IntegralMat {n : ℕ} (A : Mat n) : Prop := ∀ i j, Integral (A i j)
def IntegralVec {n : ℕ} (v : Vec n) : Prop := ∀ i, Integral (v i)

def Normalized {n : ℕ} (A : Mat n) (t : ℚ) : Prop :=
  t ≠ 0 ∧ IntegralMat (t • A) ∧
  ∀ u : ℚ, u ≠ 0 → IntegralMat (u • A) → |t| ≤ |u|

def AxialImage {n : ℕ} (A : Mat n) (axis : Vec n) : Set ℤ :=
  {z | ∃ v : Vec n, IntegralVec v ∧ A.mulVec v = (z : ℚ) • axis}

def AxialUnion {ι : Type*} {n : ℕ} (A : ι → Mat n) (t : ι → ℚ) (axis : Vec n) : Set ℤ :=
  {z | ∃ i, z ∈ AxialImage (t i • A i) axis}

end Axial
