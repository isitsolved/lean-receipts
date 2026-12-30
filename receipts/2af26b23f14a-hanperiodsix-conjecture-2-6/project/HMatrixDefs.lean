import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Common arithmetic and block conventions for Han's Conjecture 2.6. -/
namespace Han

/-- The exact power of two dividing a nonzero integer, with its odd part exhibited. -/
def Exact (e : ℕ) (a : ℤ) : Prop := ∃ k : ℤ, a = 2 ^ e * (2*k+1)

/-- Excess valuation indexed by the size left after the first two pivots. -/
def extra (n : ℕ) : ℕ :=
  if n % 6 = 0 ∨ n % 6 = 2 then 0 else if n % 6 = 1 then 1 else 2

/-- Over the residue field the new rows vanish up to a nonzero anti-diagonal. -/
def Block (S : ℕ → ℕ → ℤ) (s d : ℕ) : Prop :=
  ∀ i : ℕ, i < d →
    (∀ k : ℕ, k < s+d-1-i → 2 ∣ S (s+i) k) ∧ ¬ 2 ∣ S (s+i) (s+d-1-i)

end Han
