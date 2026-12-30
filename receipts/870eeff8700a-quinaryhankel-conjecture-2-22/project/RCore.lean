import Mathlib.Data.Int.ModEq
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# A five-step Jacobi model

Definitions for the two-bit law of the shifted base-five Mahler product.
All weights, determinants and moments below are ordinary integers.
-/
namespace FiveHan

def weight (r : ℕ) : ℤ :=
  if r = 1 then -3 else if r = 2 then -1 else 1

def DigitLaw (g : ℕ → ℤ) : Prop :=
  g 0 = 1 ∧ ∀ k r : ℕ, r < 5 → g (5*k+r) ≡ weight r * g k [ZMOD 8]

def hankel (g : ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => g (i.val+j.val+1)

def bit (n : ℕ) : ℤ :=
  if h : n % 5 = 2 then bit (n / 5) else if 3 ≤ n % 5 then 1 else 0
termination_by n
decreasing_by omega

def a : ℕ → ℤ
  | 0 => -3
  | k+1 => bit k - bit (k+1)

def c : ℕ → ℤ
  | 0 => -2
  | _+1 => -1

def u : ℕ → ℕ → ℤ
  | 0, i => if i = 0 then 1 else 0
  | t+1, 0 => a 0 * u t 0 + c 0 * u t 1
  | t+1, i+1 => u t i + a (i+1) * u t (i+1) + c (i+1) * u t (i+2)

def moment (t : ℕ) : ℤ := u t 0

def D : ℕ → ℤ
  | 0 => 1
  | 1 => -3
  | k+2 => a (k+1) * D (k+1) - c k * D k

def sign (n : ℕ) : ℤ := (-1 : ℤ) ^ (n * (n-1) / 2)

def extra (n : ℕ) : ℕ := if 2 ∣ D n then 1 else 0

/-- Sharing the initial equations here also gives the two independent proofs
of the block law and the matrix identity a common set of recursion equations. -/
theorem D_empty : D 0 = 1 := by rw [D]

theorem moment_zero : moment 0 = 1 := by simp [moment, u]

theorem a_head : a 0 = -3 := rfl
theorem a_next (n : ℕ) : a (n+1) = bit n - bit (n+1) := rfl
theorem c_head : c 0 = -2 := rfl
theorem c_next (n : ℕ) : c (n+1) = -1 := rfl

end FiveHan
