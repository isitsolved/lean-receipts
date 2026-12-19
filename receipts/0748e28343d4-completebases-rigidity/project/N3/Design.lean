import N3.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Reconstruction from a complete family

The residual map after reconstruction is idempotent. Its trace as a linear
map on the space of matrices is zero, so it vanishes. The argument gives
the bilinear second moment for arbitrary complex matrices.
-/

noncomputable section
namespace N3
open Matrix
variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]

def part (p : D → Mat D) (X : Mat D) := ∑ a, (p a * X).trace • p a

private def test (Q : Mat D) : Mat D →ₗ[ℂ] ℂ where
  toFun X := (Q * X).trace
  map_add' _ _ := by rw [Matrix.mul_add, trace_add]
  map_smul' _ _ := by rw [Matrix.mul_smul, trace_smul, RingHom.id_apply]

private def residual (P : I → D → Mat D) : Module.End ℂ (Mat D) :=
  1 + (traceLinearMap D ℂ ℂ).smulRight 1 -
  ∑ i, ∑ a, (test (P i a)).smulRight (P i a)

private theorem residual_apply (P : I → D → Mat D) (X : Mat D) :
    residual P X = X + X.trace • 1 - ∑ i, part (P i) X := by
  simp [residual, test, part, LinearMap.sum_apply]

namespace Frame
variable {P : I → D → Mat D} (h : Frame P)
include h

theorem sum_coeff (i : I) (X : Mat D) : ∑ a, (P i a * X).trace = X.trace := by
  rw [← trace_sum, ← Matrix.sum_mul, h.total, Matrix.one_mul]

theorem tr_part (i : I) (X : Mat D) : (part (P i) X).trace = X.trace := by
  simp only [part, trace_sum, trace_smul, h.tr, smul_eq_mul, mul_one, h.sum_coeff]

theorem part_test (i : I) (a : D) (X : Mat D) :
    (P i a * part (P i) X).trace = (P i a * X).trace := by
  rw [part, Matrix.mul_sum, trace_sum, Finset.sum_eq_single a]
  · rw [Matrix.mul_smul, h.idem, trace_smul, h.tr, smul_eq_mul, mul_one]
  · intro b _ hb
    rw [Matrix.mul_smul, h.ortho, if_neg (Ne.symm hb), smul_zero, trace_zero]
  · simp

theorem part_other (i j : I) (hij : i ≠ j) (a : D) (X : Mat D) :
    (P i a * part (P j) X).trace = X.trace * (Fintype.card D : ℂ)⁻¹ := by
  simp only [part, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, h.cross i j hij,
    smul_eq_mul, ← Finset.sum_mul, h.sum_coeff]

private theorem tr_residual (X : Mat D) : (residual P X).trace = 0 := by
  rw [residual_apply, trace_sub, trace_add, trace_smul, trace_one, trace_sum]
  simp only [h.tr_part, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h.count,
    Nat.cast_add, Nat.cast_one, smul_eq_mul]
  ring

variable [Nonempty D]

private theorem residual_test (i : I) (a : D) (X : Mat D) :
    (P i a * residual P X).trace = 0 := by
  classical
  rw [residual_apply, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_sum, trace_sub, trace_add, trace_smul, h.tr, smul_eq_mul, mul_one, trace_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h.part_test]
  have hs : ∑ j ∈ Finset.univ.erase i, (P i a * part (P j) X).trace = X.trace := by
    rw [Finset.sum_congr rfl fun j hj => h.part_other i j
      (Ne.symm (Finset.mem_erase.mp hj).1) a X, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ i), Finset.card_univ, h.count, Nat.add_sub_cancel, nsmul_eq_mul]
    have hn : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  rw [hs]
  ring

private theorem residual_zero : residual P = 0 := by
  have hr : IsIdempotentElem (residual P) := by
    change residual P * residual P = residual P
    apply LinearMap.ext
    intro X
    rw [Module.End.mul_apply, residual_apply P (residual P X), h.tr_residual]
    simp [part, h.residual_test]
  apply LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hr
  simp only [residual, map_sub, map_add, map_sum, LinearMap.trace_one, LinearMap.trace_smulRight,
    traceLinearMap_apply, trace_one, test, LinearMap.coe_mk, AddHom.coe_mk, h.idem, h.tr,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h.count, Mat, Module.finrank_matrix,
    Module.finrank_self, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem reconstruct (X : Mat D) : ∑ i, part (P i) X = X + X.trace • 1 := by
  have hz : residual P X = 0 := by rw [h.residual_zero]; rfl
  exact (sub_eq_zero.mp ((residual_apply P X).symm.trans hz)).symm

theorem moment (X Y : Mat D) :
    ∑ i, ∑ a, (P i a * X).trace * (P i a * Y).trace =
    (X * Y).trace + X.trace * Y.trace := by
  have e := congrArg (fun M : Mat D => (M * Y).trace) (h.reconstruct X)
  simpa only [part, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sum_mul,
    trace_add, trace_sum, trace_smul, smul_eq_mul] using e

end Frame
end N3
