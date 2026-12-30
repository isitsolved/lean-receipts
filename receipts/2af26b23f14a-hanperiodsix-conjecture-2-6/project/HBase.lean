import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring

/-! Moment functionals for the shifted binary Mahler product. -/
namespace Han
open Polynomial
noncomputable section

/-- The value at the previous index with zero on the left of the sequence. -/
def prev (g : ℕ → ℤ) (k : ℕ) : ℤ := if k = 0 then 0 else g (k-1)

/-- The special product with multiplier 1 − 2x − x². -/
structure Model (g : ℕ → ℤ) : Prop where
  zero : g 0 = 1
  even : ∀ k : ℕ, g (2*k) = g k - prev g k
  odd : ∀ k : ℕ, g (2*k+1) = -2 * g k

def mom (g : ℕ → ℤ) : ℤ[X] →ₗ[ℤ] ℤ :=
  Polynomial.lsum fun k => (g k) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)

@[simp] theorem mom_monomial (g : ℕ → ℤ) (k : ℕ) (a : ℤ) :
    mom g (monomial k a) = g k * a := by
  simp [mom, Polynomial.sum_monomial_index]

@[simp] theorem mom_X_pow (g : ℕ → ℤ) (k : ℕ) : mom g (X^k) = g k := by
  rw [← monomial_one_right_eq_X_pow, mom_monomial, mul_one]

def fm (g : ℕ → ℤ) : ℤ[X] →ₗ[ℤ] ℤ := mom (fun k => g (k+1))

@[simp] theorem fm_X_pow (g : ℕ → ℤ) (k : ℕ) : fm g (X^k) = g (k+1) := by
  simp [fm]

def van (p : ℤ[X]) : ℤ[X] := (X^2-1)*p
def v0 (g : ℕ → ℤ) (p : ℤ[X]) : ℤ := fm g (van p) / 2
def v1 (g : ℕ → ℤ) (p : ℤ[X]) : ℤ := fm g (X * van p) / 2
def beta (g : ℕ → ℤ) (p r : ℤ[X]) : ℤ := fm g (van p * van r) / 2

def sch (g : ℕ → ℤ) (p r : ℤ[X]) : ℤ :=
  17 * beta g p r + 2 * (4 * v0 g p * v0 g r + 3 * v0 g p * v1 g r +
    3 * v1 g p * v0 g r - 2 * v1 g p * v1 g r)

def sm (g : ℕ → ℤ) (u : ℕ → ℤ[X]) (i j : ℕ) : ℤ := sch g (u i) (u j)

end
end Han
