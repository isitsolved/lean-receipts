import Gao.Hurwitz
import Gao.Psi

/-! The analytic extension of Gao's real function and the three derivative shifts. -/
open Set Filter Topology Real
noncomputable section
namespace Gao

def Z (q s : ℝ) := (regular q s).re
def F (q s : ℝ) := Z q s - psi (2 - s)

theorem analyticAt_Z (q s : ℝ) : AnalyticAt ℝ (Z q) s :=
  ((diff_regular q).analyticAt _).re_ofReal

theorem analyticAt_F (q : ℝ) {s : ℝ} (hs : s < 2) : AnalyticAt ℝ (F q) s :=
  (analyticAt_Z q s).sub ((analyticAt_psi (sub_pos.mpr hs)).comp
    (analyticAt_const.sub analyticAt_id))

theorem analyticAt_F_unit (q : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    AnalyticAt ℝ (F q) s := analyticAt_F q (by linarith [hs.2])

theorem Z_eq (q : ℝ) {s : ℝ} (hs : s ≠ 1) :
    Z q s = (hurwitz q s).re - 1 / (s - 1) := by
  have hr : (1:ℂ) / ((s:ℂ) - 1) = ((1 / (s-1) : ℝ) : ℂ) := by push_cast; rfl
  rw [Z, regular_eq q (show (s:ℂ) ≠ 1 by exact_mod_cast hs), Complex.sub_re, hr, Complex.ofReal_re]

theorem F_eq (q : ℝ) {s : ℝ} (hs : s < 1) :
    F q s = (hurwitz q s).re - deriv Real.Gamma (1-s) / Real.Gamma (1-s) := by
  change F q s = (hurwitz q s).re - psi (1 - s)
  rw [F, Z_eq q hs.ne, show 2 - s = 1 - s + 1 by ring,
    psi_add_one (sub_pos.mpr hs), show 1 - s = -(s - 1) by ring, div_neg]
  ring

theorem F_continuous_endpoint (q : ℝ) :
    Tendsto (fun s : ℝ => (hurwitz q s).re - psi (1-s)) (𝓝[<] 1) (𝓝 (F q 1)) := by
  refine ((analyticAt_F q (s := 1) (by norm_num)).continuousAt.continuousWithinAt
    (s := Iio 1)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using F_eq q hs

theorem hurwitz_one (s : ℂ) : hurwitz 1 s = riemannZeta s := by
  have h : cut 1 = 0 := by simp [cut]
  simp [hurwitz, base, h]
  rw [AddCircle.coe_period, HurwitzZeta.hurwitzZeta_zero]

theorem F_one_eq {s : ℝ} (hs : s < 1) :
    F 1 s = (riemannZeta s).re - psi (1-s) := by
  rw [F_eq 1 hs, hurwitz_one]
  rfl

theorem Z_shift {q : ℝ} (hq : 0 < q) (s : ℝ) :
    Z (q+1) s = Z q s - q ^ (-s) := by
  simp only [Z, regular_add_one hq, zterm_real hq, Complex.sub_re, Complex.ofReal_re]

theorem F_shift {q : ℝ} (hq : 0 < q) (s : ℝ) :
    F (q+1) s = F q s - q ^ (-s) := by
  rw [F, F, Z_shift hq]; ring

theorem pow_neg_deriv {q : ℝ} (hq : 0 < q) (s : ℝ) :
    HasDerivAt (fun t => q ^ (-t)) (-(log q * q ^ (-s))) s := by
  convert ((hasDerivAt_id' s).neg.const_rpow hq) using 1
  simp only [Pi.neg_apply]
  ring

theorem deriv_F_shift {q s : ℝ} (hq : 0 < q) (hs : s < 2) :
    deriv (F (q+1)) s = deriv (F q) s + log q * q ^ (-s) := by
  have h := (analyticAt_F q hs).differentiableAt.hasDerivAt.sub (pow_neg_deriv hq s)
  rw [show F (q+1) = fun x => F q x - q ^ (-x) from funext (F_shift hq)]
  simpa using h.deriv

theorem deriv2_F_shift {q s : ℝ} (hq : 0 < q) (hs : s < 2) :
    deriv (deriv (F (q+1))) s = deriv (deriv (F q)) s - log q ^ 2 * q ^ (-s) := by
  have he : deriv (F (q+1)) =ᶠ[𝓝 s] fun t => deriv (F q) t + log q * q ^ (-t) := by
    filter_upwards [gt_mem_nhds hs] with t ht using deriv_F_shift hq ht
  rw [he.deriv_eq]
  refine (((analyticAt_F q hs).deriv.differentiableAt.hasDerivAt.add
    ((pow_neg_deriv hq s).const_mul (log q))).deriv).trans ?_
  ring

theorem deriv3_F_shift {q s : ℝ} (hq : 0 < q) (hs : s < 2) :
    deriv (deriv (deriv (F (q+1)))) s =
      deriv (deriv (deriv (F q))) s + log q ^ 3 * q ^ (-s) := by
  have he : deriv (deriv (F (q+1))) =ᶠ[𝓝 s]
      fun t => deriv (deriv (F q)) t - log q ^ 2 * q ^ (-t) := by
    filter_upwards [gt_mem_nhds hs] with t ht using deriv2_F_shift hq ht
  rw [he.deriv_eq]
  refine (((analyticAt_F q hs).deriv.deriv.differentiableAt.hasDerivAt.sub
    ((pow_neg_deriv hq s).const_mul (log q ^ 2))).deriv).trans ?_
  ring

/-- Shift positive odd derivatives in both parameter directions. -/
theorem positive_by_shift {g : ℝ → ℝ}
    (hb : ∀ q ∈ Icc (1:ℝ) 2, 0 < g q)
    (hu : ∀ q ≥ 1, g q ≤ g (q+1))
    (hl : ∀ q ∈ Ioo (0:ℝ) 1, g (q+1) ≤ g q)
    {q : ℝ} (hq : 0 < q) : 0 < g q := by
  rcases lt_or_ge q 1 with h | h
  · exact lt_of_lt_of_le (hb (q+1) ⟨by linarith, by linarith⟩) (hl q ⟨hq,h⟩)
  have aux : ∀ n : ℕ, ∀ y : ℝ, 1 ≤ y → y ≤ n+2 → 0 < g y := by
    intro n
    induction n with
    | zero => intro y hy hy'; exact hb y ⟨hy, by simpa using hy'⟩
    | succ n ih =>
      intro y hy hy'
      by_cases ht : y ≤ 2
      · exact hb y ⟨hy, ht⟩
      push_cast at hy'
      have hm : 1 ≤ y - 1 := by linarith
      simpa using lt_of_lt_of_le (ih (y-1) hm (by linarith)) (hu (y-1) hm)
  exact aux ⌈q⌉₊ q h (by linarith [Nat.le_ceil q])

theorem deriv3_F_pos_of_base {s : ℝ} (hs : s < 2)
    (hb : ∀ q ∈ Icc (1:ℝ) 2, 0 < deriv (deriv (deriv (F q))) s)
    {q : ℝ} (hq : 0 < q) : 0 < deriv (deriv (deriv (F q))) s := by
  refine positive_by_shift (g := fun x => deriv (deriv (deriv (F x))) s) hb ?_ ?_ hq
  · intro x hx
    dsimp only
    rw [deriv3_F_shift (zero_lt_one.trans_le hx) hs]
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (log_nonneg hx) _) (by positivity))
  · intro x hx
    dsimp only
    rw [deriv3_F_shift hx.1 hs]
    have hn : log x ^ 3 ≤ 0 := by
      rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (log_nonpos hx.1.le hx.2.le)
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hn (rpow_nonneg hx.1.le _))

theorem deriv_F_pos_of_base {s : ℝ} (hs : s < 2)
    (hb : ∀ q ∈ Icc (1:ℝ) 2, 0 < deriv (F q) s)
    {q : ℝ} (hq : 0 < q) : 0 < deriv (F q) s := by
  refine positive_by_shift (g := fun x => deriv (F x) s) hb ?_ ?_ hq
  · intro x hx
    dsimp only
    rw [deriv_F_shift (zero_lt_one.trans_le hx) hs]
    exact le_add_of_nonneg_right (mul_nonneg (log_nonneg hx) (by positivity))
  · intro x hx
    dsimp only
    rw [deriv_F_shift hx.1 hs]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (log_nonpos hx.1.le hx.2.le)
      (rpow_nonneg hx.1.le _))

end Gao
