import HMahler
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The one-step shifted Hankel determinant of the binary Mahler product. -/
namespace Han
open Polynomial

/-- Coefficient n of the input to the Hankel construction is coefficient n+1
of the product. The row and column indices both start at zero. -/
noncomputable def hankel (ρ : ℤ[X]) (n : ℕ) : ℤ :=
  (Matrix.of (fun i j : Fin n => mahler ρ (i.val+j.val+1))).det

end Han
