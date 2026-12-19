import N3.Design

/-!
# A sum-of-squares identity for the overlap equations

For each basis i let X i be a matrix with vanishing diagonal in that basis.
For ordered rays p, q put z(p,q) = tr(Pq Xᵢ Pp). The complex squares of the
symmetrized entries sum to a difference of two quadratic forms. No adjoint
condition on X is needed in this file.
-/

noncomputable section
namespace N3
open Matrix

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]

def Horizontal (P : I → D → Mat D) (X : I → Mat D) : Prop :=
  ∀ i a, (P i a * X i).trace = 0

def entry (P : I → D → Mat D) (X : I → Mat D) (p q : I × D) :=
  (P q.1 q.2 * (X p.1 * P p.1 p.2)).trace

def symmEntry (P : I → D → Mat D) (X : I → Mat D) (p q : I × D) :=
  entry P X p q + entry P X q p

namespace Frame
variable {P : I → D → Mat D} (h : Frame P) {X : I → Mat D}
include h

theorem entry_same (hx : Horizontal P X) (i : I) (a b : D) :
    entry P X (i,a) (i,b) = 0 := by
  change (P i b * (X i * P i a)).trace = 0
  rw [← Matrix.mul_assoc, trace_mul_cycle, h.ortho]
  split
  · exact hx i a
  · rw [Matrix.zero_mul, trace_zero]

private theorem mixed (i j : I) (a b : D) (S T : Mat D) :
    (P j b * (S * P i a)).trace * (P i a * (T * P j b)).trace =
      (P j b * P i a).trace * ((S * P i a) * (T * P j b)).trace := by
  let A := P i a
  let B := P j b
  change (B * (S * A)).trace * (A * (T * B)).trace =
    (B * A).trace * (S * A * (T * B)).trace
  have k : (A * (B * S) * A * (T * B)).trace =
      (B * (S * A)).trace * (A * (T * B)).trace := by
    rw [h.pure i a, Matrix.smul_mul, trace_smul, smul_eq_mul, trace_mul_cycle' B S A]
  rw [← k]
  have r : (A * (B * S) * A * (T * B)).trace =
      (B * A * B * (S * A * T)).trace := by
    rw [← Matrix.mul_assoc _ T B, trace_mul_comm _ B]
    simp only [Matrix.mul_assoc]
  rw [r, h.pure j b, Matrix.smul_mul, trace_smul, smul_eq_mul,
    trace_mul_comm B (S * A * T), ← Matrix.mul_assoc (S * A) T B]

variable [Nonempty D]

theorem entry_squares (hx : Horizontal P X) (p : I × D) :
    ∑ q : I × D, entry P X p q ^ 2 = 0 := by
  obtain ⟨i,a⟩ := p
  simp only [Fintype.sum_prod_type, entry, sq]
  rw [h.moment, Matrix.mul_assoc, ← Matrix.mul_assoc (P i a), h.pure,
      hx i a, zero_smul, Matrix.mul_zero, trace_zero, trace_mul_comm (X i),
      hx i a, zero_mul, add_zero]

omit [Nonempty D] in
private theorem block_product [DecidableEq I] (hx : Horizontal P X) (i j : I) :
    ∑ a, ∑ b, entry P X (i,a) (j,b) * entry P X (j,b) (i,a) =
    (Fintype.card D : ℂ)⁻¹ *
      ((X i * X j).trace - if i = j then (X i * X i).trace else 0) := by
  by_cases e : i = j
  · subst j
    simp [h.entry_same hx]
  rw [if_neg e, sub_zero]
  simp only [entry, h.mixed, h.cross j i (Ne.symm e), ← Finset.mul_sum, ← trace_sum,
    ← Matrix.sum_mul, h.total, Matrix.mul_one]

omit [Nonempty D] in
theorem entry_product (hx : Horizontal P X) :
    ∑ p, ∑ q, entry P X p q * entry P X q p =
    (Fintype.card D : ℂ)⁻¹ *
      (((∑ i, X i) * (∑ i, X i)).trace - ∑ i, (X i * X i).trace) := by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2
    ext
    rw [Finset.sum_comm]
  simp only [h.block_product hx, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Fintype.sum_ite_eq, ← trace_sum, ← Matrix.sum_mul]

/-- The squares here are complex squares, without conjugation. -/
theorem energy (hx : Horizontal P X) :
    ∑ p, ∑ q, symmEntry P X p q ^ 2 =
    2 * (Fintype.card D : ℂ)⁻¹ *
      (((∑ i, X i) * (∑ i, X i)).trace - ∑ i, (X i * X i).trace) := by
  have hr : ∑ p, ∑ q, entry P X q p ^ 2 = 0 := by
    rw [Finset.sum_comm]
    simp [h.entry_squares hx]
  simp only [symmEntry, add_sq, Finset.sum_add_distrib, h.entry_squares hx,
    hr, add_zero, zero_add, mul_assoc, ← Finset.mul_sum]
  rw [h.entry_product hx]

end Frame
end N3
