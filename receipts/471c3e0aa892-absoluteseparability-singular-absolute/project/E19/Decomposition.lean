import E19.Factors
import Mathlib.Tactic.Module

/-!
# Exact assembly of the three pair contributions

The equality below is a matrix identity. In particular no diagonal
remainder, separability witness or change of local basis is postulated.
-/
noncomputable section
namespace E19.Factors
open Matrix Frames Pencil
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {n : Type}

def initialBlock (B : Mat Three) (a c : ℝ) (i : Three) : Joint Three Three :=
  block 0 i (((c+a^2)/2) • atom 0 0 + c • atom i i) (outer (a • basisVec 0) (B i))
    ((a^2 * weight (B i) / c) • 1 + outer (B i) (B i))

def finalBlock (A B : Mat Three) (a c : ℝ) : Joint Three Three :=
  block 1 2 ((c-a^2*weight (B 1)/c) • 1) (slice A B 1 * (slice A B 2)ᴴ)
    ((c-a^2*weight (B 2)/c) • 1)

def remainder (A : Mat Three) (i : Three) : Joint Three Three :=
  atom i i ⊗ₖ outer (A i) (A i)

private theorem top_entry (a c : ℝ) :
    c • (1 : Mat Three) + a^2 • atom 0 0 =
      ((c+a^2)/2) • atom 0 0 + c • atom 1 1 + (((c+a^2)/2) • atom 0 0 + c • atom 2 2) := by
  rw [Pair.one_three]
  module

theorem Arranged.assemble {A B : Mat Three} {a : ℝ} (h : Arranged A B a) (c : ℝ) :
    c • (1 : Joint Three Three) + joint A B =
      initialBlock B a c 1 + initialBlock B a c 2 + finalBlock A B a c +
        remainder A 1 + remainder A 2 := by
  apply part_ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [initialBlock, finalBlock, remainder, block, slice, cols_mul, h.zero,
      h.first, outer_square, outer_basis]
  all_goals first | exact top_entry a c | module

theorem Arranged.separable {A B : Mat Three} {a c s t : ℝ} (h : Arranged A B a)
    (hm : Moments (joint A B) s t) (hst : t ≤ s) (hc : 0 < c)
    (hc2 : 4*c^2 = s^2+t^2+Certificate.K*(s-t)^2) :
    Separable (c • (1 : Joint Three Three) + joint A B) := by
  have hi (i : Three) (hi : i ≠ 0) : Separable (initialBlock B a c i) :=
    Pair.on_levels i hi hc a (B i) (h.support i hi)
  have hf : Separable (finalBlock A B a c) :=
    Spectral.last_pair (1 : Three) 2 (slice A B 1) (slice A B 2) hst (sq_nonneg a) hc
      (last_weight _ _) (last_weight _ _) (h.moments hm) hc2
  have hr (i : Three) : Separable (remainder A i) :=
    separable_product (atom_pos i) (outer_pos _)
  rw [h.assemble]
  exact ((((hi 1 (by decide)).add (hi 2 (by decide))).add hf).add (hr 1)).add (hr 2)

end E19.Factors
