import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Coeff

open Polynomial
open scoped Polynomial
namespace Menage

variable {β : Type*} [Fintype β] [DecidableEq β]

def IsRooks (R : Finset (β × β)) : Prop :=
  Set.InjOn Prod.fst (R : Set (β × β)) ∧ Set.InjOn Prod.snd (R : Set (β × β))

noncomputable def rookPoly (B : Finset (β×β)) : ℤ[X] := by
  classical
  exact ∑ R ∈ B.powerset.filter IsRooks, (-1 : ℤ[X])^R.card * X^(Fintype.card β-R.card)

/-- Factorial evaluation is linear and sends the monomial X^t to t!. -/
noncomputable def facet : ℤ[X] →ₗ[ℤ] ℤ :=
  Polynomial.lsum (fun n => (Nat.factorial n : ℤ) • LinearMap.id)

@[simp] theorem facet_X_pow (t : ℕ) : facet (X^t) = (t.factorial : ℤ) := by
  change (X^t : ℤ[X]).sum (fun n a => (Nat.factorial n : ℤ)*a) = _
  rw [←monomial_one_right_eq_X_pow]
  simp

end Menage
