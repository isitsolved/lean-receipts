import N3.Gauge

/-!
# Linearizing the projection laws

A velocity satisfying the differentiated multiplication table on each
basis is induced by commutators. If one basis and an unbiased ray are held
fixed, the common generator must be scalar.
-/
noncomputable section
namespace N3
open Matrix
variable {I D : Type} [Fintype D] [DecidableEq D] [Fintype I]

structure Tangent (P V : I → D → Mat D) : Prop where
  within : ∀ i a b, V i a * P i b + P i a * V i b = if a = b then V i a else 0
  across : ∀ i j, i ≠ j → ∀ a b, (V i a * P j b + P i a * V j b).trace = 0

def tangentGen (P V : I → D → Mat D) (i : I) := ∑ b, V i b * P i b

namespace Frame
variable {P V : I → D → Mat D} (h : Frame P)
include h

theorem tangent_move (hv : Tangent P V) (i : I) (a : D) :
    move (tangentGen P V i) (P i a) = V i a := by
  have left : tangentGen P V i * P i a = V i a * P i a := by
    rw [tangentGen, Matrix.sum_mul, Finset.sum_eq_single a]
    · rw [Matrix.mul_assoc, h.idem]
    · intro b _ hba
      rw [Matrix.mul_assoc, h.ortho, if_neg hba, Matrix.mul_zero]
    · simp
  have right : V i a + P i a * tangentGen P V i = V i a * P i a := by
    calc
      _ = ∑ b, (V i a * P i b + P i a * V i b) * P i b := by
        simp only [Matrix.add_mul, Matrix.mul_assoc, h.idem, Finset.sum_add_distrib,
          ← Matrix.mul_sum, h.total, Matrix.mul_one, tangentGen]
      _ = _ := by simp [hv.within, ite_mul]
  rw [move, left, ← right, add_sub_cancel_right]

theorem tangent_trace (hv : Tangent P V) (i : I) (a : D) : (V i a).trace = 0 := by
  rw [← h.tangent_move hv, move, trace_sub, trace_mul_comm, sub_self]

theorem tangent_stationary (hv : Tangent P V) : Stationary P (tangentGen P V) := by
  intro i a j b
  rw [h.tangent_move hv, h.tangent_move hv]
  by_cases hi : i = j
  · subst j
    rw [hv.within]
    split
    · exact h.tangent_trace hv _ _
    · exact trace_zero _ _
  · exact hv.across i j hi a b

theorem scalar_at (Y : Mat D) (i : I) (a : D) (he : move Y (P i a) = 0) :
    Y * P i a = (P i a * Y).trace • P i a := by
  have hc := sub_eq_zero.mp he
  rw [← h.pure, ← hc, Matrix.mul_assoc, h.idem]

variable [Nonempty D]

theorem scalar_generator (Y : Mat D) {r s : I} (e : D) (hrs : r ≠ s)
    (hr : ∀ a, move Y (P r a) = 0) (hs : move Y (P s e) = 0) :
    Y = (P s e * Y).trace • (1 : Mat D) := by
  have hn : (Fintype.card D : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
  have hh (a : D) : (P r a * Y).trace = (P s e * Y).trace := by
    apply mul_right_cancel₀ hn
    have t := h.scalar_at Y r a (hr a)
    have g : P r a * Y = (P r a * Y).trace • P r a := (sub_eq_zero.mp (hr a)).symm.trans t
    calc
      _ = (P r a * Y * P s e).trace := by
        conv_rhs => rw [g, Matrix.smul_mul, trace_smul, smul_eq_mul, h.cross r s hrs]
      _ = _ := by
        rw [Matrix.mul_assoc, h.scalar_at Y s e hs, Matrix.mul_smul, trace_smul,
          smul_eq_mul, h.cross r s hrs]
  calc
    Y = ∑ a, Y * P r a := by rw [← Matrix.mul_sum, h.total, Matrix.mul_one]
    _ = _ := by
      simp_rw [fun a => h.scalar_at Y r a (hr a), hh]
      rw [← Finset.smul_sum, h.total]

theorem tangent_zero (hv : Tangent P V) {r s : I} (e : D) (hrs : r ≠ s)
    (hr : ∀ a, V r a = 0) (hs : V s e = 0) : V = 0 := by
  let Y := generator P (tangentGen P V)
  have he (i : I) (a : D) : move Y (P i a) = V i a :=
    (h.rigidity (h.tangent_stationary hv) i a).symm.trans (h.tangent_move hv i a)
  have hy := h.scalar_generator Y e hrs (fun a => (he r a).trans (hr a)) ((he s e).trans hs)
  funext i a
  change V i a = 0
  rw [← he, hy, move, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, sub_self]

end Frame
end N3
