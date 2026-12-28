import QiEighth

/-! Strict curvature of the arcsine ratio, including the removable singularity. -/
open Filter Set Real
open scoped Topology ContDiff
noncomputable section
namespace QiSine
set_option maxHeartbeats 2800000

theorem analytic_slope {f : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0) (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (dslope f 0) x := by
  have ha : AnalyticAt ℝ (fun t => (f t-f 0)/t) x :=
    (hf.sub analyticAt_const).div analyticAt_id hx
  apply ha.congr
  filter_upwards [eventually_ne_nhds hx] with y hy
  simp [dslope_of_ne _ hy, slope_def_field]

theorem analytic_B (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    AnalyticAt ℝ (B n) x := by
  by_cases hz : x = 0
  · subst x
    exact QiGeneral.rAn _ _
  have ha : AnalyticAt ℝ arcsin x :=
    (Real.contDiffAt_arcsin (n := ω) hx.1.ne' hx.2.ne).analyticAt
  have hg : AnalyticAt ℝ (QiGeneral.G 1) x := by
    unfold QiGeneral.G
    simp only [pow_one]
    exact analytic_slope hz ha
  have hs (k : ℕ) : AnalyticAt ℝ (QiGeneral.shifted (QiGeneral.G 1) k) x := by
    induction k with
    | zero => exact hg
    | succ k ih => exact analytic_slope hz ih
  exact analyticAt_const.mul (hs _)

theorem analytic_max {x : ℝ} {f : ℝ → ℝ} (hf : AnalyticAt ℝ f x)
    (h : ∀ᶠ y in 𝓝 x, f y ≤ f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hp
  have hn := hf.deriv.deriv.continuousAt.eventually (lt_mem_nhds hp)
  have hs : ∀ᶠ y in 𝓝 x, f y ≤ f x ∧ AnalyticAt ℝ f y ∧ 0 < deriv (deriv f) y :=
    h.and (hf.eventually_analyticAt.and hn)
  obtain ⟨l,u,hx,hh⟩ := hs.exists_Ioo_subset
  have hconv : StrictConvexOn ℝ (Ioo l u) f := by
    apply strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
    · exact fun y hy => (hh hy).2.1.continuousAt.continuousWithinAt
    · exact fun y hy => (hh hy).2.2
  let ε := min (x-l) (u-x)/2
  have he : 0 < ε := half_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  have h₁ : x-ε ∈ Ioo l u := by
    have hε : 2*ε ≤ x-l := by unfold ε; linarith [min_le_left (x-l) (u-x)]
    constructor <;> linarith [hx.2]
  have h₂ : x+ε ∈ Ioo l u := by
    have hε : 2*ε ≤ u-x := by unfold ε; linarith [min_le_right (x-l) (u-x)]
    constructor <;> linarith [hx.1]
  have hc := hconv.2 h₁ h₂ (by linarith) (show (0:ℝ)<1/2 by norm_num)
    (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show (1:ℝ)/2*(x-ε)+1/2*(x+ε)=x by ring] at hc
  linarith [(hh h₁).1,(hh h₂).1]

theorem supporting_curvature {x c : ℝ} {f : ℝ → ℝ} (hf : AnalyticAt ℝ f x) (hc : c < 0)
    (h : ∀ᶠ y in 𝓝 x, f y ≤ f x + c*(y^2-x^2)) : deriv (deriv f) x < 0 := by
  let g := fun y : ℝ => f y - c*y^2
  have hg : AnalyticAt ℝ g x := hf.sub (analyticAt_const.mul (analyticAt_id.pow _))
  have hm : ∀ᶠ y in 𝓝 x, g y ≤ g x := by
    filter_upwards [h] with y hy
    unfold g
    linarith
  have he : deriv g =ᶠ[𝓝 x] (fun y => deriv f y - (2*c)*y) := by
    filter_upwards [hf.eventually_analyticAt] with y hy
    have hd := hy.differentiableAt.hasDerivAt.sub (((hasDerivAt_id' y).pow 2).const_mul c)
    unfold g
    erw [hd.deriv]
    ring
  have hs := analytic_max hg hm
  rw [he.deriv_eq] at hs
  have hd := hf.deriv.differentiableAt.hasDerivAt.sub ((hasDerivAt_id' x).const_mul (2*c))
  erw [hd.deriv] at hs
  linarith

theorem eighth_deriv (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    deriv (deriv (fun t => B n t / B (n+1) t)) x < 0 := by
  have hx' := in_range hx
  have hb : 0 < B (n+1) x := by
    rw [B, normalized _ hx']
    exact div_pos (mp _ hx') (pp _)
  have hp := div_pos (pp (n+1)) (pp n)
  apply supporting_curvature ((analytic_B n hx).div (analytic_B (n+1) hx) hb.ne')
    (mul_neg_of_pos_of_neg hp (slope_neg n hx'))
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  have hy' := in_range hy
  simp only [Pi.div_apply, ratio_B n hx', ratio_B n hy']
  linear_combination (P (n+1)/P n) * support n hy' hx'

end QiSine
#print axioms QiSine.eighth_deriv

