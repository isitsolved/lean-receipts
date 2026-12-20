import B26.Cyclic

/-!
For an odd form x, multiplication by x squares to zero. Bound the
energies of both multiplication and its adjoint on the same test state,
using the sharp ratios for the two relevant cuts.
-/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r k m : ℕ} {x y : State ι} {D : ℝ}

theorem odd_square (hx : Degree p x) (hp : p % 2 = 1) : wedge x x = 0 := by
  have he := wedge_swap hx hx
  have ho : Odd p := Nat.odd_iff.mpr hp
  rw [(ho.mul ho).neg_one_pow, neg_one_smul] at he
  funext s
  have e := congrFun he s
  simp only [Pi.neg_apply] at e
  exact (mul_eq_zero.mp (show (2:ℂ)*wedge x x s = 0 by
    rw [two_mul,← eq_neg_iff_add_eq_zero]; exact e)).resolve_left (by norm_num)

theorem odd_double (hx : Degree p x) (hp : p % 2 = 1) (v : State ι) :
    wedge x (wedge x v) = 0 := by
  rw [← wedge_assoc hx, odd_square hx hp]
  funext s
  simp [wedge]

lemma cut_adjoint (u v w : State ι) :
    ip v (rightCut u w) = ip (wedge u v) w := by
  simpa only [innerC,Complex.re_sum,ip] using congrArg Complex.re (inner_rightCut u v w)

/-- The bound on the incoming map and the bound on the outgoing map
can be used simultaneously on any vector of the middle degree. -/
theorem odd_energy (hx : Degree p x) (hp : p % 2 = 1) (hn : Fock.sq x = 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hin : Bound ι p k a) (hout : Bound ι p (p+k) b)
    (hy : Degree (p+k) y) :
    b * Fock.sq (rightCut x y) + a * Fock.sq (wedge x y) ≤ a*b*Fock.sq y := by
  let u := rightCut x y
  let v := wedge x u
  have hu : Degree k u := rightCut_degree hx hy
  have hv : Degree (p+k) v := wedge_deg hx hu
  have h0 := hin x u hx hu
  rw [hn, mul_one] at h0
  have hvy : ip v y = Fock.sq u := (cut_adjoint x u y).symm
  let z := (-1 : ℝ) • v + a • y
  have hz : Degree (p+k) z := fun i hi => by simp [z,hv i hi,hy i hi]
  have he : Fock.sq z ≤ a^2 * Fock.sq y - a * Fock.sq u := by
    rw [show z = (-1:ℝ) • v + a • y from rfl, sq_expand, sq_scale,
      ip_comm v, ip_smul, ip_comm y, hvy]
    change Fock.sq v ≤ a * Fock.sq u at h0
    linarith only [h0]
  have hh := hout x z hx hz
  have hw : wedge x z = a • wedge x y := by
    have hv0 : wedge x v = 0 := odd_double hx hp u
    rw [show z = (-1:ℝ) • v + a • y from rfl, wedge_ar, wedge_singleR, hv0,
      smul_zero, zero_add, wedge_singleR]
  rw [hw,sq_scale,hn,mul_one] at hh
  have hf := hh.trans (mul_le_mul_of_nonneg_left he hb)
  apply le_of_mul_le_mul_left _ ha
  change a * (b * Fock.sq u + _) ≤ _
  linarith only [hf]

theorem Worst.energy (h : Worst p q r x y D) (hp : p % 2 = 1)
    {u : State ι} (hu : Degree (p+k) u) (hd : Fintype.card ι = p+(p+k)+m) :
    factor p (p+k) m * Fock.sq (rightCut x u) +
    factor p k (p+m) * Fock.sq (wedge x u) ≤
      D * factor p k (p+m) * factor p (p+k) m * Fock.sq u := by
  have hD : 0 < D := zero_lt_one.trans h.large
  have he := odd_energy h.dx hp h.nx (mul_pos hD (factor_pos p k (p+m)))
    (mul_pos hD (factor_pos p (p+k) m)).le
    (h.controls p k (p+m) (by omega)) (h.controls p (p+k) m hd) hu
  apply le_of_mul_le_mul_left _ hD
  linarith only [he]

theorem Maximizes.orthogonal (h : Maximizes p q x y)
    (hf : 0 < Fock.sq (wedge x y)) (hp : p % 2 = 1) :
    rightCut x y = 0 := by
  have e := h.right
  have he : Fock.sq (wedge x y) * Fock.sq (rightCut x y) = 0 := by
    change Fock.sq (wedge x y) * ip (rightCut x y) (rightCut x y) = 0
    rw [cut_adjoint, ip_comm, ← ip_smul, ← e,
      ip_comm, cut_adjoint, odd_double h.dx hp]
    simp [ip]
  exact (sq_zero_iff _).mp ((mul_eq_zero.mp he).resolve_left hf.ne')

theorem Worst.orthogonal (h : Worst p q r x y D) (hp : p % 2 = 1) :
    rightCut x y = 0 :=
  h.toMaximizes.orthogonal h.positive hp

end
end B26.Color
