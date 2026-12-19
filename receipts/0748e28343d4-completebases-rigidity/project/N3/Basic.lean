import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Complete families of mutually unbiased bases

Columns are basis vectors. The definition allows arbitrary complex entries and
requires all pairs of different bases to be unbiased.
-/

noncomputable section
namespace N3
open Matrix
open scoped ComplexOrder

abbrev Mat (D : Type) := Matrix D D ℂ

variable {D I : Type} [Fintype D] [DecidableEq D]

structure IsMUB (B : I → Mat D) : Prop where
  unitary : ∀ i, B i ∈ unitaryGroup D ℂ
  unbiased : ∀ i j, i ≠ j → ∀ a b,
    Complex.normSq (((B i)ᴴ * B j) a b) = (Fintype.card D : ℝ)⁻¹

def HasMUBs (d k : ℕ) : Prop := ∃ B : Fin k → Mat (Fin d), IsMUB B

/-- The existential question in Open Quantum Problems N3. -/
def Question : Prop := ∃ d : ℕ, 2 ≤ d ∧ ¬ IsPrimePow d ∧ HasMUBs d (d+1)

theorem negative_iff : ¬ Question ↔
    ∀ d : ℕ, 2 ≤ d → HasMUBs d (d+1) → IsPrimePow d := by
  unfold Question
  grind

def ray (v : D → ℂ) := vecMulVec v (star v)

def atoms (B : I → Mat D) (i : I) (a : D) : Mat D := ray ((B i).col a)

omit [DecidableEq D] in
theorem ray_compress (v : D → ℂ) (X : Mat D) :
    ray v * X * ray v = (ray v * X).trace • ray v := by
  rw [ray, vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
      trace_vecMulVec, dotProduct_comm v]

omit [DecidableEq D] in
theorem ray_trace (v w : D → ℂ) :
    (ray v * ray w).trace = (Complex.normSq (star v ⬝ᵥ w) : ℂ) := by
  rw [ray, ray, vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_smul,
      trace_vecMulVec, dotProduct_comm v, star_dotProduct w v, Complex.star_def,
      smul_eq_mul, Complex.mul_conj]

/-- Properties of the rank-one projections in a complete family. -/
structure Frame [Fintype I] (P : I → D → Mat D) : Prop where
  count : Fintype.card I = Fintype.card D + 1
  herm : ∀ i a, (P i a)ᴴ = P i a
  tr : ∀ i a, (P i a).trace = 1
  pure : ∀ i a (X : Mat D), P i a * X * P i a = (P i a * X).trace • P i a
  ortho : ∀ i a b, P i a * P i b = if a = b then P i a else 0
  total : ∀ i, ∑ a, P i a = 1
  cross : ∀ i j, i ≠ j → ∀ a b, (P i a * P j b).trace = (Fintype.card D : ℂ)⁻¹

omit [DecidableEq D] in
theorem col_inner (U V : Mat D) (a b : D) :
    star (U.col a) ⬝ᵥ V.col b = (Uᴴ * V) a b := by
  simp [dotProduct, Matrix.mul_apply, Matrix.col]

variable {B : I → Mat D}

theorem IsMUB.inner (h : IsMUB B) (i : I) (a b : D) :
    star ((B i).col a) ⬝ᵥ (B i).col b = if a = b then 1 else 0 := by
  have hi : (B i)ᴴ * B i = 1 := (mem_unitaryGroup_iff'.mp (h.unitary i))
  rw [col_inner, hi, one_apply]

theorem IsMUB.frame [Fintype I] (h : IsMUB B)
    (hc : Fintype.card I = Fintype.card D + 1) : Frame (atoms B) where
  count := hc
  herm i a := by simp [atoms, ray]
  tr i a := by
    rw [atoms, ray, trace_vecMulVec, dotProduct_comm, h.inner, if_pos rfl]
  pure i a X := ray_compress _ _
  ortho i a b := by
    simp only [atoms, ray, vecMulVec_mul_vecMulVec, vecMulVec_smul, h.inner]
    split
    · subst b
      rw [one_smul]
    · rw [zero_smul]
  total i := by
    have hi : B i * (B i)ᴴ = 1 := mem_unitaryGroup_iff.mp (h.unitary i)
    rw [← hi]
    ext a b
    simp [Matrix.sum_apply, atoms, ray, vecMulVec_apply, Matrix.mul_apply, Matrix.col]
  cross i j hij a b := by
    rw [atoms, atoms, ray_trace, col_inner, h.unbiased i j hij, Complex.ofReal_inv,
      Complex.ofReal_natCast]

theorem Frame.idem [Fintype I] {P : I → D → Mat D} (h : Frame P) (i : I) (a : D) :
    P i a * P i a = P i a := by rw [h.ortho, if_pos rfl]

end N3
