import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! §7. A two-constants estimate on two half disks gives the central
derivative bound directly, without a Chebyshev interpolation or truncation.
On the upper half-disk the auxiliary real exponent is x²-y²+2y.
It is nonnegative on the diameter and at least 1 on the circle. -/
noncomputable section
namespace Trinomial.LabelSupport
open Complex Metric

def shield (e : ℝ) (z : ℂ) := z^2 - 2*(e:ℂ)*Complex.I*z

lemma shield_re (e : ℝ) (z : ℂ) :
    (shield e z).re = z.re^2 - z.im^2 + 2*e*z.im := by
  simp [shield,pow_two]

lemma shield_upper {e : ℝ} (he : e=1 ∨ e= -1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (shield e z).re ≤ 3*‖z‖ := by
  have hh := Complex.abs_im_le_norm z
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  have heq : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm,Complex.normSq_apply]
  rw [shield_re]
  rcases he with rfl|rfl <;> nlinarith [norm_nonneg z,sq_nonneg z.im]

def semiDisk (e : ℝ) := {z : ℂ | ‖z‖ ≤ 1} ∩ {z : ℂ | 0 ≤ e*z.im}

lemma semiDisk_closed (e : ℝ) : IsClosed (semiDisk e) :=
  (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im))

lemma semiDisk_edge {e : ℝ} (he : e=1 ∨ e= -1) {z : ℂ} (hz : z ∈ frontier (semiDisk e)) :
    (z.im=0 ∧ ‖z‖ ≤ 1) ∨ (1 ≤ (shield e z).re ∧ ‖z‖ ≤ 1) := by
  obtain ⟨h1,h2⟩ := (semiDisk_closed e).frontier_subset hz
  change ‖z‖ ≤ 1 at h1
  change 0 ≤ e*z.im at h2
  by_cases h : z.im=0
  · exact Or.inl ⟨h,h1⟩
  have hn : ‖z‖ = 1 := by
    by_contra hne
    have hp : 0 < e*z.im := lt_of_le_of_ne h2 (Ne.symm
      (mul_ne_zero (by rcases he with rfl|rfl <;> norm_num) h))
    apply hz.2
    rw [mem_interior_iff_mem_nhds]
    apply Filter.inter_mem
    · exact continuous_norm.continuousAt.preimage_mem_nhds (Iic_mem_nhds (h1.lt_of_ne hne))
    · exact (continuous_const.mul Complex.continuous_im).continuousAt.preimage_mem_nhds
        (Ici_mem_nhds hp)
  have hh := Complex.abs_im_le_norm z
  rw [hn] at hh
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  have heq : 1 = z.re * z.re + z.im * z.im := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,hn,one_pow]
  right
  refine ⟨?_,h1⟩
  rw [shield_re]
  rcases he with rfl|rfl <;> nlinarith

theorem two_constants_half {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    {w : ℝ} (hw : 1 ≤ w)
    (hc : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ w)
    (hr : ∀ t : ℝ, |t| ≤ 1 → ‖f t‖ ≤ Real.sqrt w)
    {e : ℝ} (he : e=1 ∨ e= -1) {z : ℂ} (hz : ‖z‖ ≤ 1) (hs : 0 ≤ e*z.im) :
    ‖f z‖ ≤ Real.sqrt w * Real.exp (3*Real.log w*‖z‖) := by
  let a := Real.log w
  have hp : 0 < w := by linarith
  have ha : 0 ≤ a := Real.log_nonneg hw
  let g := fun t => f t * Complex.exp (-((a:ℂ)*shield e t))
  have hg : Differentiable ℂ g := by
    unfold g shield
    exact hd.mul ((differentiable_const _).mul ((differentiable_id.pow 2).sub
      ((differentiable_const _).mul differentiable_id))).neg.cexp
  have hge (t : ℂ) : ‖g t‖ = ‖f t‖ / Real.exp (a*(shield e t).re) := by
    rw [show g t = f t * Complex.exp (-((a:ℂ)*shield e t)) from rfl,
      norm_mul,Complex.norm_exp,Complex.neg_re,Complex.re_ofReal_mul,Real.exp_neg,div_eq_mul_inv]
  have hedge (t : ℂ) (ht : t ∈ frontier (semiDisk e)) : ‖g t‖ ≤ Real.sqrt w := by
    rw [hge,div_le_iff₀ (Real.exp_pos _)]
    rcases semiDisk_edge he ht with ⟨h1,h2⟩|⟨h1,h2⟩
    · have ht' : t = (t.re:ℂ) := by apply Complex.ext <;> simp [h1]
      have hb := hr t.re ((Complex.abs_re_le_norm t).trans h2)
      rw [← ht'] at hb
      apply hb.trans
      apply le_mul_of_one_le_right (Real.sqrt_nonneg _)
      rw [Real.one_le_exp_iff,shield_re,h1]
      simp
      exact mul_nonneg ha (sq_nonneg _)
    · apply (hc t h2).trans
      refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_sqrt.mpr hw))
      rw [← Real.exp_log hp]
      exact Real.exp_le_exp.mpr (le_mul_of_one_le_right ha h1)
  have hbounded : Bornology.IsBounded (semiDisk e) := by
    apply (Metric.isBounded_closedBall (x:=(0:ℂ)) (r:=1)).subset
    intro t ht
    simpa [Metric.mem_closedBall] using (show ‖t‖ ≤ 1 from ht.1)
  have hb := Complex.norm_le_of_forall_mem_frontier_norm_le hbounded hg.diffContOnCl hedge
    (subset_closure (show z ∈ semiDisk e from ⟨hz,hs⟩))
  rw [hge,div_le_iff₀ (Real.exp_pos _)] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _))
  exact (mul_le_mul_of_nonneg_left (shield_upper he hz) ha).trans_eq (by unfold a;ring)

theorem central_derivative {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    {w : ℝ} (hw : 1 ≤ w)
    (hc : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ w)
    (hr : ∀ t : ℝ, |t| ≤ 1 → ‖f t‖ ≤ Real.sqrt w) :
    ‖deriv f 0‖ ≤ Real.sqrt w * Real.exp 1 * (3*Real.log w + 1) := by
  let r := (3*Real.log w + 1)⁻¹
  have ha := Real.log_nonneg hw
  have hpos : 0 < 3*Real.log w + 1 := by linarith
  have hr0 : 0 < r := inv_pos.mpr hpos
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have he : 3*Real.log w*r ≤ 1 := by
    unfold r
    rw [← div_eq_mul_inv,div_le_one hpos]
    linarith
  have hbound : ∀ z ∈ sphere (0:ℂ) r, ‖f z‖ ≤ Real.sqrt w * Real.exp 1 := by
    intro z hz
    have hh : ‖z‖ = r := by simpa [Metric.mem_sphere] using hz
    have hs : ‖f z‖ ≤ Real.sqrt w * Real.exp (3*Real.log w*‖z‖) := by
      rcases le_total 0 z.im with h|h
      · exact two_constants_half hd hw hc hr (Or.inl rfl) (hh.le.trans hr1) (by simpa using h)
      · exact two_constants_half hd hw hc hr (Or.inr rfl) (hh.le.trans hr1) (by simpa using h)
    rw [hh] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (Real.sqrt_nonneg _))
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hd.diffContOnCl hbound
  simpa [r] using h
#print axioms central_derivative
end Trinomial.LabelSupport

