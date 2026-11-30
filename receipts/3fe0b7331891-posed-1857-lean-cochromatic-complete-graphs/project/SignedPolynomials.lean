import SignedColorings
import SignedSwitching
import Mathlib.Algebra.Polynomial.Roots

open Polynomial
open scoped Polynomial

namespace SignedExample

/-- The defining evaluations for one half of a signed chromatic polynomial:
even palette sizes with no zero, or odd sizes with one self-opposite zero. -/
def Represents (s : Signing) (odd : Bool) (P : ℤ[X]) : Prop :=
  ∀ m : ℕ, P.eval (↑(2*m + odd.toNat) : ℤ) =
    (Fintype.card (SignedColoring s odd m .univ) : ℤ)

theorem polynomial_eq_of_palette_counts {s t : Signing} {odd : Bool} {P Q : ℤ[X]}
    (hP : Represents s odd P) (hQ : Represents t odd Q)
    (same : ∀ m, count s odd m .univ = count t odd m .univ) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  let paletteSize : ℕ → ℤ := fun m => (2*m+odd.toNat : ℕ)
  have inj : Function.Injective paletteSize := by
    intro a b eq
    dsimp [paletteSize] at eq
    have : 2*a+odd.toNat = 2*b+odd.toNat := by exact_mod_cast eq
    omega
  apply (Set.infinite_range_of_injective inj).mono
  rintro x ⟨m,rfl⟩
  show P.eval ((2*m+odd.toNat : ℕ) : ℤ) = Q.eval _
  rw [hP, hQ, signed_coloring_count, signed_coloring_count, same]

#print axioms polynomial_eq_of_palette_counts
end SignedExample
