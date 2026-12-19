import N3.Constants
import N3.Gauge

/-!
# Arithmetic rigidity of complete mutually unbiased bases

Apply an arbitrary field derivation entry by entry. The projection laws imply
that it acts by commutators on each basis. Since all overlaps are rational,
the generator is common to the entire family. Traces of words are therefore
algebraic, including all the phase invariants needed for dephasing.
-/

noncomputable section
namespace N3
open Matrix

variable {δ : ℂ →+ ℂ}

namespace Leibniz
variable (hd : Leibniz δ)
include hd

theorem one : δ 1 = 0 := by
  have h := hd 1 1
  rw [mul_one, mul_one, one_mul] at h
  exact (add_left_cancel (show δ 1 + δ 1 = δ 1 + 0 by rw [← h, add_zero]))

theorem nat (n : ℕ) : δ n = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, map_add, hd.one, ih, add_zero]

theorem inv_nat (n : ℕ) : δ (n : ℂ)⁻¹ = 0 := by
  by_cases hn : (n : ℂ) = 0
  · rw [hn, _root_.inv_zero, map_zero]
  have e := hd n (n : ℂ)⁻¹
  rw [mul_inv_cancel₀ hn, hd.one, hd.nat, zero_mul, zero_add] at e
  exact (mul_eq_zero.mp e.symm).resolve_left hn

variable {D : Type} [Fintype D]

theorem matrix (A B : Mat D) : δ.mapMatrix (A * B) = δ.mapMatrix A * B + A * δ.mapMatrix B := by
  ext i j
  change δ ((A * B) i j) = _
  unfold Leibniz at hd
  simp only [Matrix.mul_apply, map_sum, hd, Finset.sum_add_distrib, Matrix.add_apply,
    AddMonoidHom.mapMatrix_apply, Matrix.map_apply]

omit [Fintype D] in
theorem identity [DecidableEq D] : δ.mapMatrix (1 : Mat D) = 0 := by
  ext i j
  change δ ((1 : Mat D) i j) = 0
  rw [one_apply]
  split
  · exact hd.one
  · exact map_zero _

end Leibniz

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]

def diffGen (δ : ℂ →+ ℂ) (P : I → D → Mat D) (i : I) : Mat D :=
  ∑ a, δ.mapMatrix (P i a) * P i a

omit [DecidableEq D] in
theorem diff_trace (δ : ℂ →+ ℂ) (A : Mat D) :
    δ A.trace = (δ.mapMatrix A).trace := by
  simp [Matrix.trace, map_sum]

namespace Frame
variable {P : I → D → Mat D} (h : Frame P)
include h

theorem diff_move (hd : Leibniz δ) (i : I) (a : D) :
    move (diffGen δ P i) (P i a) = δ.mapMatrix (P i a) := by
  have left : diffGen δ P i * P i a = δ.mapMatrix (P i a) * P i a := by
    rw [diffGen, Matrix.sum_mul, Finset.sum_eq_single a]
    · rw [Matrix.mul_assoc, h.idem]
    · intro b _ hba
      rw [Matrix.mul_assoc, h.ortho, if_neg hba, Matrix.mul_zero]
    · simp
  have right : δ.mapMatrix (P i a) + P i a * diffGen δ P i =
      δ.mapMatrix (P i a) * P i a := by
    calc
      _ = ∑ b, δ.mapMatrix (P i a * P i b) * P i b := by
        simp only [hd.matrix, Matrix.add_mul, Matrix.mul_assoc, h.idem, Finset.sum_add_distrib,
          ← Matrix.mul_sum, h.total, Matrix.mul_one, diffGen]
      _ = _ := by
        rw [Finset.sum_eq_single a]
        · rw [h.idem]
        · intro b _ hb
          rw [h.ortho, if_neg (Ne.symm hb), map_zero, Matrix.zero_mul]
        · simp
  rw [move, left, ← right, add_sub_cancel_right]

theorem diff_stationary (hd : Leibniz δ) : Stationary P (diffGen δ P) := by
  intro i a j b
  rw [h.diff_move hd, h.diff_move hd, ← hd.matrix, ← diff_trace]
  by_cases e : i = j
  · subst j
    rw [h.ortho]
    split
    · rw [h.tr, hd.one]
    · rw [trace_zero, map_zero]
  · rw [h.cross i j e, hd.inv_nat]

variable [Nonempty D]

theorem diff_common (hd : Leibniz δ) (i : I) (a : D) :
    δ.mapMatrix (P i a) = move (generator P (diffGen δ P)) (P i a) :=
  (h.diff_move hd i a).symm.trans (h.rigidity (h.diff_stationary hd) i a)

theorem diff_word (hd : Leibniz δ) (w : List (I × D)) :
    δ.mapMatrix (w.map fun p => P p.1 p.2).prod =
    move (generator P (diffGen δ P)) (w.map fun p => P p.1 p.2).prod := by
  induction w with
  | nil => simp [hd.identity, move]
  | cons p w ih =>
    simp only [List.map_cons, List.prod_cons, hd.matrix, h.diff_common hd, ih, move]
    noncomm_ring

/-- In any dimension, the trace of every word in the rank-one projections
of a complete complex MUB family is algebraic over the rational numbers. -/
theorem algebraic_word (w : List (I × D)) :
    IsAlgebraic ℚ (w.map fun p => P p.1 p.2).prod.trace := by
  apply algebraic_of_constant
  intro δ hd
  rw [diff_trace, h.diff_word hd, move, trace_sub, trace_mul_comm, sub_self]

theorem four_cycle (i j k l : I) (a b c d : D) :
    IsAlgebraic ℚ (P i a * P j b * P k c * P l d).trace := by
  simpa [Matrix.mul_assoc] using h.algebraic_word [(i,a), (j,b), (k,c), (l,d)]

end Frame

theorem IsMUB.algebraic_word [Nonempty D] {B : I → Mat D} (h : IsMUB B)
    (hc : Fintype.card I = Fintype.card D + 1) (w : List (I × D)) :
    IsAlgebraic ℚ (w.map fun p => atoms B p.1 p.2).prod.trace :=
  (h.frame hc).algebraic_word w

end N3
