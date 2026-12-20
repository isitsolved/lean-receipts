import E19.Factors
import Mathlib.Tactic.Module

/-!
# An interval of absolutely separable matrices on three by n

If the spectrum of a perturbation Y lies between zero and r, the matrix
r I + Y is separable in every global basis. Each off-diagonal block of Y
has squared norm at most (r/2)², by centering at the midpoint.
-/
noncomputable section
namespace E19.Band
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {n : Type} [Fintype n] [DecidableEq n]

theorem centered {Y : Mat n} (hp : Y.PosSemidef) {r : ℝ} (hu : Y ≤ r • 1) :
    (Y - (r/2) • 1)ᴴ * (Y - (r/2) • 1) ≤ (r/2)^2 • 1 := by
  let Z := CFC.sqrt Y
  have hz : Z * Z = Y := CFC.sqrt_mul_sqrt_self Y hp.nonneg
  have hZ : Zᴴ = Z := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian.eq
  have h := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hu)).mul_mul_conjTranspose_same Z
  have h₁ : Z*Y*Z = Y*Y := by
    rw [← hz, ← Matrix.mul_assoc, Matrix.mul_assoc (Z*Z)]
  rw [hZ, Matrix.mul_sub, Matrix.sub_mul, h₁, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hz] at h
  apply sub_nonneg.mp
  convert h.nonneg using 1
  simp only [conjTranspose_sub, hp.isHermitian.eq, conjTranspose_smul, star_trivial,
    conjTranspose_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]
  module

omit [Fintype n] [DecidableEq n] in
theorem part_sub {m : Type} (X Y : Joint m n) (i j : m) :
    part (X-Y) i j = part X i j - part Y i j := rfl

omit [Fintype n] [DecidableEq n] in
theorem part_adj {m : Type} (X : Joint m n) (i j : m) :
    (part X i j)ᴴ = part Xᴴ j i := rfl

omit [DecidableEq n] in
theorem part_squared (Z : Joint Three n) (j : Three) :
    part (Zᴴ*Z) j j = ∑ i, (part Z i j)ᴴ * part Z i j := by
  ext x y
  simp [part, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

theorem part_bound (Z : Joint Three n) (i j : Three) {b : ℝ} (h : Zᴴ * Z ≤ b • 1) :
    (part Z i j)ᴴ * part Z i j ≤ b • 1 := by
  have hs := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).submatrix (j, ·)
  change (part (b • 1 - Zᴴ*Z) j j).PosSemidef at hs
  rw [part_sub, part_smul, part_one, if_pos rfl, part_squared] at hs
  exact (Finset.single_le_sum (f := fun i => (part Z i j)ᴴ * part Z i j)
    (fun _ _ => (Matrix.posSemidef_conjTranspose_mul_self _).nonneg)
    (Finset.mem_univ i)).trans (sub_nonneg.mp hs.nonneg)

theorem edge {Y : Joint Three n} (hp : Y.PosSemidef) {r : ℝ} (hu : Y ≤ r • 1)
    (hr : 0 < r) (i j : Three) (hne : i ≠ j) :
    Separable (block i j ((r/2) • (1 : Mat n)) (part Y i j) ((r/2) • 1)) := by
  have h := part_bound _ i j (centered hp hu)
  rw [part_sub, part_smul, part_one, if_neg hne, smul_zero, sub_zero, pow_two] at h
  exact Phase.contraction i j (by positivity) (by positivity) h

theorem separable {Y : Joint Three n} (hp : Y.PosSemidef) {r : ℝ} (hu : Y ≤ r • 1)
    (hr : 0 ≤ r) : Separable (r • (1 : Joint Three n) + Y) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [zero_smul] at hu
    rw [zero_smul, le_antisymm hu hp.nonneg, add_zero]
    exact Separable.zero
  have hd (i : Three) : Separable (atom i i ⊗ₖ part Y i i) :=
    separable_product (atom_pos i) (hp.submatrix (i, ·))
  have he := edge hp hu h
  have hs := (((((he 0 1 (by decide)).add (he 0 2 (by decide))).add
    (he 1 2 (by decide))).add (hd 0)).add (hd 1)).add (hd 2)
  convert hs using 1
  apply part_ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [block, part_adj, hp.isHermitian.eq]
  all_goals module

theorem absolute {Y : Joint Three n} (hp : Y.PosSemidef) {r : ℝ} (hu : Y ≤ r • 1)
    (hr : 0 ≤ r) : ASep (r • (1 : Joint Three n) + Y) := by
  intro U
  let W := (U : Joint Three n)
  have he : W*Wᴴ = 1 := Frames.right U.property
  have hh := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hu)).mul_mul_conjTranspose_same W
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, he] at hh
  change Separable (W * (r • 1 + Y) * Wᴴ)
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, he]
  exact separable (hp.mul_mul_conjTranspose_same W) (sub_nonneg.mp hh.nonneg) hr

end E19.Band
