import E19.Local
import E19.States
import E19.Contraction
import Mathlib.Tactic.Module

/-!
# Sharp white-noise threshold for a pure state on two qutrits

In Schmidt coordinates each pair `i,j` consumes `d i * d j` at the
four corners of that pair. The remaining diagonal entries are nonnegative
by the sum of the three squared Schmidt coefficients.
-/
noncomputable section
namespace E19.RankOne
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

def tile (i j : Three) : Joint Three Three :=
  block i j (atom i i + atom j j) (atom i j) (atom i i + atom j j)

theorem tile_sep (i j : Three) : Separable (tile i j) := by
  let X := atom (0 : Two) 1
  have e : (1 : Mat Two) = atom 0 0 + atom 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [atom]
  have he : Xᴴ*X = atom 1 1 := by
    simp [X, atom, Matrix.single_mul_single_same]
  have h : Xᴴ*X ≤ ((1:ℝ)*1) • 1 := by
    rw [he, one_mul, one_smul, e]
    exact le_add_of_nonneg_left (atom_pos _).nonneg
  have hs := Phase.contraction (0 : Two) 1 zero_lt_one zero_lt_one h
  rw [one_smul, e] at hs
  have ht := block_map i j (incl i j) hs
  simpa only [tile, X, Matrix.mul_add, Matrix.add_mul, map_atom, incl_zero, incl_one,
    outer_basis] using ht

def residue (d : Three → ℝ) (i j k : Three) : Mat Three :=
  (1/2 + d i ^ 2 - d i * d j - d i * d k) • atom i i +
    (1/2 - d i * d j) • atom j j + (1/2 - d i * d k) • atom k k

theorem residue_pos (d : Three → ℝ) (i j k : Three)
    (h : d i ^ 2 + d j ^ 2 + d k ^ 2 = 1) : (residue d i j k).PosSemidef := by
  apply Matrix.PosSemidef.add
  · apply Matrix.PosSemidef.add
    · apply (atom_pos _).smul
      nlinarith [sq_nonneg (d i - d j), sq_nonneg (d i - d k), sq_nonneg (d i)]
    · apply (atom_pos _).smul
      nlinarith [sq_nonneg (d i - d j), sq_nonneg (d k)]
  · apply (atom_pos _).smul
    nlinarith [sq_nonneg (d i - d k), sq_nonneg (d j)]

def ket (d : Three → ℝ) := flat (diagonal fun i => (d i : ℂ))

theorem ket_part (d : Three → ℝ) (i j : Three) :
    part (outer (ket d) (ket d)) i j = (d i * d j) • atom i j := by
  have he (k : Three) : (fun l => ket d (k,l)) = d k • basisVec k := by
    funext l
    by_cases h : k = l
    · subst l
      simp [ket, flat, basisVec, Complex.real_smul]
    · simp [ket, flat, basisVec, h, Ne.symm h]
  change outer (fun l => ket d (i,l)) (fun l => ket d (j,l)) = _
  rw [he, he, outer_scale, outer_basis]

theorem ket_norm (d : Three → ℝ) (h : star (ket d) ⬝ᵥ ket d = 1) :
    d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 1 := by
  rw [dot_weight, Complex.ofReal_eq_one] at h
  simp [weight, ket, flat, Fintype.sum_prod_type, Fin.sum_univ_succ] at h
  simpa [pow_two, add_assoc] using h

theorem diagonal_sep (d : Three → ℝ) (hd : ∀ i, 0 ≤ d i)
    (h : star (ket d) ⬝ᵥ ket d = 1) :
    Separable ((1/2 : ℝ) • (1 : Joint Three Three) + outer (ket d) (ket d)) := by
  have hn := ket_norm d h
  have ht (i j : Three) := (tile_sep i j).scale (mul_nonneg (hd i) (hd j))
  have hr (i j k : Three) (hs : d i ^ 2 + d j ^ 2 + d k ^ 2 = 1) :=
    separable_product (atom_pos i) (residue_pos d i j k hs)
  have hs := (((((ht 0 1).add (ht 0 2)).add (ht 1 2)).add (hr 0 1 2 hn)).add
    (hr 1 0 2 (by linarith only [hn]))).add (hr 2 0 1 (by linarith only [hn]))
  convert hs using 1
  apply part_ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [tile, block, ket_part, residue]
  all_goals try rw [Pair.one_three]
  all_goals module

theorem sharp {x : Sites → ℂ} (hx : star x ⬝ᵥ x = 1) :
    Separable ((1/2 : ℝ) • (1 : Joint Three Three) + outer x x) := by
  obtain ⟨U,V,d,hu,hv,hd,he⟩ := svd (shape x)
  have h : (U ⊗ₖ Vᵀ) *ᵥ x = ket d := by
    simpa only [flat_action, flat_shape, ket] using congrArg flat he
  have hnorm := (dot_unitary (local_unitary hu hv) x x).trans hx
  rw [h] at hnorm
  apply undo hu hv
  rw [map_outer, h]
  exact diagonal_sep d hd hnorm

end E19.RankOne
