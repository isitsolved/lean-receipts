import SquarePencil
import SquarePencilReduction

/-!
# Symmetric polynomials generating squares

MathOverflow question 58717.  The classification includes the degenerate
solutions with zero linear coefficient, as well as the intended nondegenerate
case discussed in the original question.
-/

namespace SquarePencil
open MvPolynomial

/-- For more than four variables a symmetric linear pencil produces a square
at a variable exactly when its linear coefficient vanishes and its constant
coefficient already is a square. -/
theorem symmetric_square_iff {n : ℕ} (hn : 4 < n) (i₀ : Fin n)
    (S₁ S₂ : MvPolynomial (Fin n) ℚ) (h₁ : S₁.IsSymmetric) (h₂ : S₂.IsSymmetric) :
    IsSquare (S₁ + X i₀ * S₂) ↔ S₂ = 0 ∧ IsSquare S₁ := by
  constructor
  · intro h
    have he : S₂ = 0 := by
      by_contra hnz
      obtain ⟨P,hP⟩ := (isSquare_iff_exists_sq _).mp h
      obtain ⟨A,B,c,y,z,hB,hc,hy,hz⟩ := exists_five hn i₀ S₁ S₂ P h₁ h₂ hnz hP.symm
      exact no_five A B hB c hc y hy z hz
    exact ⟨he, by simpa [he] using h⟩
  · rintro ⟨rfl,h⟩
    simpa using h

#print axioms symmetric_square_iff
end SquarePencil
