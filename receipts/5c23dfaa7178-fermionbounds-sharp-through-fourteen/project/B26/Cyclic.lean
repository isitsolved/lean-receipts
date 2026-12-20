import B26.Ratio

/-!
Rotate a maximizing pair to a maximizing pair for a different cut
in the same dimension. Turn comparisons against the normalized
exterior product into inequalities between two input marginals.
-/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r k : ℕ} {x y : State ι} {D : ℝ}

theorem Maximizes.closed (h : Maximizes p q x y) (hd : Fintype.card ι = p+q+r) :
    wedge y (holes (wedge x y)) = Fock.sq (wedge x y) • holes x := by
  let F := Fock.sq (wedge x y)
  have hb : Bound ι q r F := h.bound.swap.cycle (by omega) (sq_nn _) |>.swap
  have ht := hb y _ h.dy (holes_degree hd (wedge_deg h.dx h.dy))
  rw [holes_sq, h.ny, mul_one] at ht
  have he : Fock.sq ((-F) • holes x + wedge y (holes (wedge x y))) = 0 := by
    refine le_antisymm ?_ (sq_nn _)
    rw [sq_expand, holes_sq, h.nx, ← volume_cycle h.dx]
    change 1 * (-F) ^ 2 + 2 * F * -F + _ ≤ 0
    change _ ≤ F * F at ht
    linarith
  have h0 := (sq_zero_iff _).mp he
  rw [neg_smul, add_comm, ← sub_eq_add_neg, sub_eq_zero] at h0
  exact h0

def third (x y : State ι) : State ι :=
  (Real.sqrt (Fock.sq (wedge x y)))⁻¹ • holes (wedge x y)

theorem Maximizes.third_product (h : Maximizes p q x y) (hd : Fintype.card ι = p+q+r) :
    wedge y (third x y) = Real.sqrt (Fock.sq (wedge x y)) • holes x := by
  rw [third, wedge_singleR, h.closed hd, smul_smul]
  congr 1
  have he := Real.sq_sqrt (sq_nn (wedge x y))
  generalize Real.sqrt (Fock.sq (wedge x y)) = s at *
  rw [← he]
  by_cases hs : s = 0
  · simp [hs]
  field_simp

theorem Maximizes.third_sq (h : Maximizes p q x y) (hd : Fintype.card ι = p+q+r) :
    Fock.sq (wedge y (third x y)) = Fock.sq (wedge x y) := by
  rw [h.third_product hd, sq_scale, holes_sq, h.nx, mul_one, Real.sq_sqrt (sq_nn _)]

theorem Maximizes.rotate (h : Maximizes p q x y) (hd : Fintype.card ι = p+q+r)
    (hp : 0 < Fock.sq (wedge x y)) : Maximizes q r y (third x y) where
  dx := h.dy
  dy := by
    intro s hs
    simp [third, holes_degree hd (wedge_deg h.dx h.dy) s hs]
  nx := h.ny
  ny := by
    rw [third, sq_scale, holes_sq, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  bound := by
    rw [h.third_sq hd]
    exact h.bound.swap.cycle (by omega) hp.le |>.swap

theorem Worst.positive (h : Worst p q r x y D) : 0 < Fock.sq (wedge x y) := by
  rw [h.sharp]
  exact mul_pos (zero_lt_one.trans h.large) (factor_pos ..)

theorem Worst.rotate (h : Worst p q r x y D) : Worst q r p y (third x y) D where
  toMaximizes := h.toMaximizes.rotate h.dim h.positive
  dim := by have := h.dim; omega
  large := h.large
  controls := h.controls
  sharp := by
    rw [h.toMaximizes.third_sq h.dim, h.sharp, factor, factor, yang_cycle]

lemma rightCut_scale (a : ℝ) (u v : State ι) :
    rightCut u (a • v) = a • rightCut u v := by
  funext b
  simp only [rightCut, cut, Pi.smul_apply, Complex.real_smul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split <;> ring

theorem Worst.holes_compare (h : Worst p q r x y D) {v : State ι}
    (hv : Degree k v) (hk : k ≤ q) :
    factor p q r * Fock.sq (rightCut v y) ≤
      factor (q-k) r (p+k) * Fock.sq (rightCut v (holes x)) := by
  have ht := h.rotate.compare hv hk
  rw [h.toMaximizes.third_sq h.dim, h.toMaximizes.third_product h.dim,
    rightCut_scale, sq_scale, Real.sq_sqrt h.positive.le,
    show factor q r p = factor p q r from (yang_cycle ..).symm] at ht
  apply le_of_mul_le_mul_left _ h.positive
  linarith only [ht]

end
end B26.Color
