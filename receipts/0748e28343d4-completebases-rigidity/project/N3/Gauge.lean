import N3.Rigidity

/-!
# Removing the freedom to change coordinates

Subtract one common generator and the diagonal of each remaining matrix.
The centered generators are horizontal and sum to zero, and induce exactly
the original motion modulo a common change of basis.
-/

noncomputable section
namespace N3
open Matrix

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]

def off (p : D → Mat D) (X : Mat D) := X - part p X

def generator (P : I → D → Mat D) (X : I → Mat D) : Mat D :=
  (Fintype.card D : ℂ)⁻¹ • ∑ i, off (P i) (X i)

theorem move_sub (A B Q : Mat D) : move (A - B) Q = move A Q - move B Q := by
  unfold move
  noncomm_ring

theorem move_trace (A B C : Mat D) :
    (move A B * C + B * move A C).trace = 0 := by
  unfold move
  rw [show (A * B - B * A) * C + B * (A * C - C * A) =
      A * (B * C) - B * C * A by noncomm_ring,
      trace_sub, trace_mul_comm A, sub_self]

namespace Frame
variable {P : I → D → Mat D} (h : Frame P)
include h

theorem move_part (i : I) (a : D) (Y : Mat D) :
    move (part (P i) Y) (P i a) = 0 := by
  unfold move part
  rw [Matrix.sum_mul, Matrix.mul_sum, sub_eq_zero]
  apply Finset.sum_congr rfl
  intro b _
  rw [Matrix.smul_mul, Matrix.mul_smul, h.ortho, h.ortho]
  by_cases he : b = a
  · subst b
    rfl
  · rw [if_neg he, if_neg (Ne.symm he)]

theorem move_off (i : I) (a : D) (Y : Mat D) :
    move (off (P i) Y) (P i a) = move Y (P i a) := by
  rw [off, move_sub, h.move_part, sub_zero]

theorem off_test (i : I) (a : D) (Y : Mat D) :
    (P i a * off (P i) Y).trace = 0 := by
  rw [off, Matrix.mul_sub, trace_sub, h.part_test, sub_self]

theorem tr_generator (X : I → Mat D) : (generator P X).trace = 0 := by
  simp [generator, off, trace_smul, trace_sum, trace_sub, h.tr_part]

variable [Nonempty D]

theorem off_sum (Y : Mat D) (ht : Y.trace = 0) :
    ∑ i, off (P i) Y = (Fintype.card D : ℂ) • Y := by
  simp only [off, Finset.sum_sub_distrib, h.reconstruct, ht, zero_smul, add_zero,
    Finset.sum_const, Finset.card_univ, h.count, add_smul, one_smul, add_sub_cancel_right,
    Nat.cast_smul_eq_nsmul]

theorem centered_sum (X : I → Mat D) :
    ∑ i, (off (P i) (X i) - off (P i) (generator P X)) = 0 := by
  have hn : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, h.off_sum _ (h.tr_generator X), generator,
    smul_smul, mul_inv_cancel₀ hn, one_smul, sub_self]

/-- Every infinitesimal motion preserving the overlaps is one common
conjugation. Arbitrary complex generators are allowed. -/
theorem rigidity {X : I → Mat D} (hs : Stationary P X) (i : I) (a : D) :
    move (X i) (P i a) = move (generator P X) (P i a) := by
  let Y := generator P X
  let Z (j : I) := off (P j) (X j) - off (P j) Y
  have ha : Horizontal P Z := by
    intro j b
    rw [show Z j = _ from rfl, Matrix.mul_sub, trace_sub, h.off_test, h.off_test, sub_zero]
  have he (j : I) (b : D) : move (Z j) (P j b) = move (X j) (P j b) - move Y (P j b) := by
    unfold Z
    rw [move_sub, h.move_off, h.move_off]
  have hz : Stationary P Z := by
    intro j b k c
    rw [he, he, Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_comm, trace_sub,
      hs j b k c, move_trace, sub_zero]
  have heq := he i a
  rw [h.centered_zero ha (h.centered_sum X) hz i, move, Matrix.zero_mul,
    Matrix.mul_zero, sub_zero] at heq
  exact sub_eq_zero.mp heq.symm

end Frame

/-- Infinitesimal rigidity stated directly for the original unitary bases. -/
theorem IsMUB.rigidity [Nonempty D] {B : I → Mat D} (h : IsMUB B)
    (hc : Fintype.card I = Fintype.card D + 1) {X : I → Mat D}
    (hs : Stationary (atoms B) X) :
    ∃ Y : Mat D, ∀ i a, move (X i) (atoms B i a) = move Y (atoms B i a) :=
  ⟨generator (atoms B) X, (h.frame hc).rigidity hs⟩

end N3
