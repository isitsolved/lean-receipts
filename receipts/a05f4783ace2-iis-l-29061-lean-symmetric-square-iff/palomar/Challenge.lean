module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a05f4783ace2; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem SquarePencil.symmetric_square_iff :
    ∀ {n : ℕ},
      4 < n →
        ∀ (i₀ : Fin n) (S₁ S₂ : MvPolynomial (Fin n) ℚ),
          S₁.IsSymmetric → S₂.IsSymmetric → (IsSquare (S₁ + MvPolynomial.X i₀ * S₂) ↔ S₂ = 0 ∧ IsSquare S₁) := by
  sorry

end