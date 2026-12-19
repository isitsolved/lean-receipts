import N3.Energy

/-!
# Rigidity of complete MUBs under infinitesimal changes of basis

Each basis has its own generator X i, which need not be skew-Hermitian.
The displacement of P i a is [X i, P i a]. The linearized overlap equations
ask that the first derivative of every pairwise trace be zero.
-/

noncomputable section
namespace N3
open Matrix
open scoped ComplexOrder
variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]

def move (X Q : Mat D) := X * Q - Q * X

def Stationary (P : I → D → Mat D) (X : I → Mat D) : Prop :=
  ∀ i a j b, (move (X i) (P i a) * P j b + P i a * move (X j) (P j b)).trace = 0

def adj (X : I → Mat D) : I → Mat D := fun i => (X i)ᴴ

namespace Frame
variable {P : I → D → Mat D} (h : Frame P) {X Y : I → Mat D}
include h

theorem horizontal_adj (hx : Horizontal P X) : Horizontal P (adj X) := by
  intro i a
  have e := congrArg star (hx i a)
  rw [← trace_conjTranspose, conjTranspose_mul, h.herm, trace_mul_comm, star_zero] at e
  exact e

theorem stationary_symm (hs : Stationary P X) (p q : I × D) :
    symmEntry P (adj X) p q = star (symmEntry P X p q) := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  have e := hs i a j b
  simp only [move, Matrix.sub_mul, Matrix.mul_sub, trace_add, trace_sub] at e
  rw [trace_mul_comm (X i * P i a), trace_mul_comm (P i a * X i),
      ← Matrix.mul_assoc (P i a) (X j)] at e
  apply star_injective
  simp only [symmEntry, entry, adj, star_add, ← trace_conjTranspose, conjTranspose_mul, h.herm,
    conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp only [Matrix.mul_assoc] at e
  rw [trace_mul_cycle' (P i a) (X i) (P j b), trace_mul_cycle' (P j b) (X j) (P i a)]
  linear_combination -e

variable [Nonempty D]

theorem centered_energy (hx : Horizontal P X) (hz : ∑ i, X i = 0) :
    ∑ p, ∑ q, symmEntry P X p q ^ 2 =
      -(2 * (Fintype.card D : ℂ)⁻¹) * ∑ i, (X i * X i).trace := by
  rw [h.energy hx, hz, Matrix.zero_mul, trace_zero, zero_sub, neg_mul, mul_neg]

theorem polarized (hx : Horizontal P X) (hz : ∑ i, X i = 0)
    (hy : Horizontal P Y) (hw : ∑ i, Y i = 0) :
    ∑ p, ∑ q, symmEntry P X p q * symmEntry P Y p q =
      -(2 * (Fintype.card D : ℂ)⁻¹) * ∑ i, (X i * Y i).trace := by
  have ha : Horizontal P (X + Y) := by
    intro i a
    rw [Pi.add_apply, Matrix.mul_add, trace_add, hx, hy, add_zero]
  have hb : ∑ i, (X + Y) i = 0 := by simp [Finset.sum_add_distrib, hz, hw]
  have add (p q : I × D) : symmEntry P (X + Y) p q =
      symmEntry P X p q + symmEntry P Y p q := by
    simp only [symmEntry, entry, Pi.add_apply, Matrix.add_mul, Matrix.mul_add, trace_add]
    ring
  have e := h.centered_energy ha hb
  have r (i : I) : ((X + Y) i * (X + Y) i).trace =
      (X i * X i).trace + 2 * (X i * Y i).trace + (Y i * Y i).trace := by
    simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add, trace_add, trace_mul_comm (Y i) (X i)]
    ring
  simp only [add, r, add_sq, Finset.sum_add_distrib, h.centered_energy hx hz,
    h.centered_energy hy hw, mul_assoc, ← Finset.mul_sum] at e
  linear_combination e / 2

theorem centered_zero (hx : Horizontal P X) (hz : ∑ i, X i = 0)
    (hs : Stationary P X) (i : I) : X i = 0 := by
  have hw : ∑ i, adj X i = 0 := by
    unfold adj
    rw [← conjTranspose_sum, hz, conjTranspose_zero]
  have e := h.polarized (h.horizontal_adj hx) hw hx hz
  have hn : 0 ≤ ∑ p, ∑ q, symmEntry P (adj X) p q * symmEntry P X p q :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => by
      rw [h.stationary_symm hs]
      exact star_mul_self_nonneg _
  have ht (j : I) : 0 ≤ (adj X j * X j).trace :=
    (posSemidef_conjTranspose_mul_self _).trace_nonneg
  have hzero : ∑ j, (adj X j * X j).trace = 0 := by
    have hp : 0 < 2 * (Fintype.card D : ℂ)⁻¹ := by
      exact mul_pos (by norm_num) (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    rw [e, neg_mul, neg_nonneg] at hn
    have hz' := le_antisymm hn (mul_nonneg hp.le (Finset.sum_nonneg fun j _ => ht j))
    exact (mul_eq_zero.mp hz').resolve_left hp.ne'
  have t := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ht j)).mp hzero i (Finset.mem_univ _)
  exact conjTranspose_mul_self_eq_zero.mp
    ((posSemidef_conjTranspose_mul_self (X i)).trace_eq_zero_iff.mp t)

end Frame
end N3
