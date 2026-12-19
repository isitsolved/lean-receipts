module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2693a8b22d04; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem CoulombTransform.coulomb_from_exchange :
    ∀ (ξ q₁ q₂ ε : ℝ) (φ : SchwartzMap Theory.QEDCoulomb.Space ℂ),
      ∫ (k : Theory.QEDCoulomb.Space), Theory.QEDCoulomb.staticKernel ξ q₁ q₂ ε k • (FourierTransform.fourier φ) k =
        ∫ (x : Theory.QEDCoulomb.Space), Theory.QEDCoulomb.potential q₁ q₂ ε x • φ x := by
  sorry

end