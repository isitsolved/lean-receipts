import E19.RankOne

/-!
# The complement of a pure state on two qutrits

In Schmidt coordinates the complement is a sum of three embedded
two-qubit blocks. These are separable by explicit positive Gram
decompositions on both sides of the PPT test.
-/
noncomputable section
namespace E19.RankOne
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

/-- A positive block formed by concatenating two vectors. -/
theorem stitched {n : Type} [Finite n] (x y : n → ℂ) :
    (block (0 : Two) 1 (outer x x) (outer x y) (outer y y)).PosSemidef := by
  let z : Two × n → ℂ := fun i => if i.1 = 0 then x i.2 else y i.2
  have he : block (0 : Two) 1 (outer x x) (outer x y) (outer y y) = outer z z := by
    apply part_ext
    intro a b
    fin_cases a <;> fin_cases b <;> simp [block] <;> rfl
  rw [he]
  exact outer_pos _

theorem extend_block {n : Type} [Finite n] {A B D E F : Mat n}
    (hp : (block (0 : Two) 1 A B D).PosSemidef) (he : E.PosSemidef)
    (hf : F.PosSemidef) :
    (block (0 : Two) 1 (A+E) B (D+F)).PosSemidef := by
  have h := (hp.add ((atom_pos 0).kronecker he)).add ((atom_pos 1).kronecker hf)
  convert h using 1
  simp only [block, kronecker_add]
  abel

def antiTile {m : Type} [DecidableEq m] (i j : m) (a b : ℝ) : Joint m m :=
  block i j (b^2 • atom i i + atom j j) (-(a*b) • atom i j)
    (atom i i + a^2 • atom j j)

theorem small_tile (a b : ℝ) (h : (a*b)^2 ≤ 1) :
    Separable (antiTile (0 : Two) 1 a b) := by
  let e := basisVec (0 : Two)
  let f := basisVec (1 : Two)
  apply Pair.ppt_pair
  · have H := extend_block (stitched (b • e) ((-a) • f)) (atom_pos 1) (atom_pos 0)
    simpa only [e, f, outer_square, outer_scale, outer_basis, neg_sq, mul_neg,
      mul_comm b a, add_comm (a^2 • atom (1 : Two) 1)] using H
  · have hr : 0 ≤ 1-(a*b)^2 := sub_nonneg.mpr h
    have H := extend_block (stitched ((1:ℝ) • f) ((-(a*b)) • e))
      ((atom_pos 0).smul (sq_nonneg b))
      (((atom_pos 0).smul hr).add ((atom_pos 1).smul (sq_nonneg a)))
    simp only [e, f, outer_square, outer_scale, outer_basis, neg_sq, one_pow, one_mul] at H
    rw [one_smul] at H
    rw [Matrix.conjTranspose_smul, star_trivial, atom_adj]
    rwa [add_comm (atom 1 1), ← add_assoc ((a*b)^2 • atom (0 : Two) 0), ← add_smul,
      add_sub_cancel, one_smul] at H

theorem antiTile_sep (i j : Three) (a b : ℝ) (h : (a*b)^2 ≤ 1) :
    Separable (antiTile i j a b) := by
  have hs := small_tile a b h
  unfold antiTile at *
  have ht := block_map i j (incl i j) hs
  simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    map_atom, incl_zero, incl_one, outer_basis] using ht

theorem diagonal_complement (d : Three → ℝ) (hn : star (ket d) ⬝ᵥ ket d = 1) :
    Separable ((1 : Joint Three Three) - outer (ket d) (ket d)) := by
  have hs := ket_norm d hn
  have bound (i j k : Three) (h : d i ^ 2 + d j ^ 2 + d k ^ 2 = 1) :
      (d i * d j)^2 ≤ 1 := by
    have hi : d i ^ 2 ≤ 1 := by nlinarith
    have hj : d j ^ 2 ≤ 1 := by nlinarith
    rw [mul_pow]
    simpa only [mul_one] using mul_le_mul hi hj (sq_nonneg _) zero_le_one
  have h₁ := antiTile_sep 0 1 (d 0) (d 1) (bound 0 1 2 hs)
  have h₂ := antiTile_sep 0 2 (d 0) (d 2) (bound 0 2 1 (by linarith only [hs]))
  have h₃ := antiTile_sep 1 2 (d 1) (d 2) (bound 1 2 0 (by linarith only [hs]))
  convert (h₁.add h₂).add h₃ using 1
  have hsub (A B : Joint Three Three) (i j : Three) :
      part (A-B) i j = part A i j - part B i j := rfl
  apply part_ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hsub, ket_part, antiTile, block, Matrix.conjTranspose_smul, ← pow_two]
  all_goals try rw [Pair.one_three]
  all_goals first
    | module
    | (rw [show d 0 ^ 2 = 1 - d 1 ^ 2 - d 2 ^ 2 by linarith only [hs]]; module)

theorem complement {x : Sites → ℂ} (hx : star x ⬝ᵥ x = 1) :
    Separable ((1 : Joint Three Three) - outer x x) := by
  obtain ⟨U,V,d,hu,hv,_,he⟩ := svd (shape x)
  have h : (U ⊗ₖ Vᵀ) *ᵥ x = ket d := by
    simpa only [flat_action, flat_shape, ket] using congrArg flat he
  have hnorm := (dot_unitary (local_unitary hu hv) x x).trans hx
  rw [h] at hnorm
  rw [sub_eq_add_neg, ← one_smul ℝ (1 : Joint Three Three)]
  apply undo hu hv
  rw [one_smul, Matrix.mul_neg, Matrix.neg_mul, map_outer, h, ← sub_eq_add_neg]
  exact diagonal_complement d hnorm

end E19.RankOne
