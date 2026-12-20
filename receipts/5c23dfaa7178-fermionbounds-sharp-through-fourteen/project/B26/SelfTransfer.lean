import B26.OddOperator

/-!
Comparing contractions of one input against exterior multiplication by
the other. Taking the derivatives of the second input as test forms
gives an inequality between the mixed and unmixed two-copy moments.
-/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r k : ℕ} {x y : State ι} {D : ℝ}

lemma cut_holes (hy : Degree q y) (v : State ι) :
    rightCut v (holes y) = holes (wedge y v) := by
  have e (u : State ι) :
      ip u (rightCut v (holes y)) = ip u (holes (wedge y v)) := by
    rw [cut_adjoint, ip_comm (wedge v u), ← volume_left,
      ← wedge_assoc hy, volume_left, ip_comm]
  let w := (-1 : ℝ) • holes (wedge y v) + rightCut v (holes y)
  have hz : Fock.sq w = 0 := by
    have h := e w
    change ip ((-1 : ℝ) • holes (wedge y v) + rightCut v (holes y)) w = 0
    rw [ip_add, ip_smul, ip_comm _ w, ip_comm _ w, h]
    ring
  have h0 := (sq_zero_iff w).mp hz
  rw [show w = (-1 : ℝ) • holes (wedge y v) + rightCut v (holes y) from rfl,
    neg_one_smul, add_comm, ← sub_eq_add_neg, sub_eq_zero] at h0
  exact h0

theorem Worst.cut_bound (h : Worst p q r x y D) {v : State ι}
    (hv : Degree k v) (hk : k ≤ p) :
    factor p q r * Fock.sq (rightCut v x) ≤
      factor (p-k) r (q+k) * Fock.sq (wedge y v) := by
  have e := h.flip.holes_compare hv hk
  rw [cut_holes h.dy, holes_sq, show factor q p r = factor p q r from yang_swap ..] at e
  exact e

/-- The mixed quantity is the trace overlap of the two k-particle
marginals when y has k+1 particles. -/
def cutOverlap (x y : State ι) : ℝ :=
  ∑ i, Fock.sq (rightCut (ann i y) x)

def selfEnergy (y : State ι) : ℝ :=
  ∑ i, Fock.sq (wedge y (ann i y))

theorem Worst.self_transfer (h : Worst p (k+1) r x y D) (hk : k ≤ p) :
    factor p (k+1) r * cutOverlap x y ≤
      factor (p-k) r (k+1+k) * selfEnergy y := by
  rw [cutOverlap, selfEnergy, mul_sum, mul_sum]
  exact sum_le_sum fun i _ => h.cut_bound (ann_deg h.dy i) hk

theorem Worst.third_transfer (h : Worst p (k+1) r x y D) (hk : k ≤ r) :
    factor p (k+1) r * cutOverlap (third x y) y ≤
      factor (r-k) p (k+1+k) * selfEnergy y := by
  have e := h.rotate.flip.self_transfer hk
  rw [show factor r (k+1) p = factor p (k+1) r by
    unfold factor
    rw [yang_swap, ← yang_cycle]] at e
  exact e

end
end B26.Color
