module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ea672cf49413; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OAI.LinearAlgebra.SpectralBooks.formalOmega
--   OAI.LinearAlgebra.SpectralBooks.formalAlpha

theorem OAI.LinearAlgebra.SpectralBooks.square_exponent :
    ∀ (F : Type u_1) [inst : Field F],
      OAI.LinearAlgebra.SpectralBooks.formalOmega F 1 1 1 = 9 / 4 := by
  sorry

theorem OAI.LinearAlgebra.SpectralBooks.dual_exponent :
    ∀ (F : Type u_1) [inst : Field F],
      OAI.LinearAlgebra.SpectralBooks.formalAlpha F = 1 / 2 := by
  sorry

theorem OAI.LinearAlgebra.SpectralBooks.rectangular_exponent :
    ∀ (F : Type u_1) [inst : Field F] (a b c : ℝ),
      OAI.LinearAlgebra.SpectralBooks.formalOmega F a b c =
        have A := max a 0;
        have B := max b 0;
        have C := max c 0;
        have x := max A (max B C);
        have z := min A (min B C);
        have y := A + B + C - x - z;
        x + y + max ((x + y) * z - x * y) 0 ^ 2 / (4 * x * y * z) := by
  sorry

end