import Gao.EMSum
import Gao.IntegralAnalytic
import Gao.EMModel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Euler–Maclaurin for the actual analytic continuation, with the pole removed. -/
open Set Filter Topology Real MeasureTheory
noncomputable section
namespace Gao

def emZ (q s : ℝ) :=
  -(∫ x in Ioc 1 q, x ^ (-s)) + q ^ (-s) / 2 + s * q ^ (-s-1) / 12 + emRemainder q s

lemma analyticAt_emZ {q s : ℝ} (hq : 1 ≤ q) (hs : -1 < s) :
    AnalyticAt ℝ (emZ q) s := by
  have h₀ := analyticAt_finite_integral q hs
  have h₁ : AnalyticAt ℝ (fun u : ℝ => q ^ (-u)) s := by
    simp_rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hq)]
    exact (analyticAt_const.mul analyticAt_id.neg).rexp'
  have h₂ : AnalyticAt ℝ (fun u : ℝ => q ^ (-u-1)) s := by
    simp_rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hq)]
    exact (analyticAt_const.mul (analyticAt_id.neg.sub analyticAt_const)).rexp'
  have h₃ : AnalyticAt ℝ (emRemainder q) s := by
    rw [show emRemainder q = _ from funext (emRemainder_def q)]
    exact (AnalyticAt.neg (AnalyticAt.div (AnalyticAt.mul
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
      (analyticAt_id.add analyticAt_const)) analyticAt_const (by norm_num))).mul
      (analyticAt_bernoulli_integral hq hs)
  unfold emZ
  exact ((h₀.neg.add (h₁.div analyticAt_const (by norm_num))).add
    ((analyticAt_id.mul h₂).div analyticAt_const (by norm_num))).add h₃

theorem Z_eq_emZ {q s : ℝ} (hq : 1 ≤ q) (hs : -1 < s) :
    Z q s = emZ q s := by
  have h₁ : AnalyticOnNhd ℝ (Z q) (Ioi (-1)) := fun x _ => analyticAt_Z q x
  have h₂ : AnalyticOnNhd ℝ (emZ q) (Ioi (-1)) := fun _ hx => analyticAt_emZ hq hx
  refine h₁.eqOn_of_preconnected_of_eventuallyEq h₂ isPreconnected_Ioi
    (show (2:ℝ) ∈ Ioi (-1) by norm_num) ?_ hs
  filter_upwards [lt_mem_nhds (show (1:ℝ) < 2 by norm_num)] with u hu
  have ht : 1 < u := hu
  have hh : (0 : ℝ) ∉ uIcc 1 q := by rw [uIcc_of_le hq]; simp
  rw [Z_eq q ht.ne', hurwitz_em_of_gt_one hq ht, boundary, emZ,
    ← intervalIntegral.integral_of_le hq,
    integral_rpow (Or.inr ⟨by linarith, hh⟩), Real.one_rpow,
    show -u + 1 = 1-u by ring, show 1-u = -(u-1) by ring, div_neg]
  ring

/-- The full expansion in Section 2, including both endpoints. -/
theorem F_eq_emModel {q s : ℝ} (hq : 1 ≤ q) (hs : -1 < s) :
    F q s = emModel q s := by
  rw [F, Z_eq_emZ hq hs, emZ, emModel]
  ring

theorem F_em_eventually {q s : ℝ} (hq : 1 ≤ q) (hs : -1 < s) :
    F q =ᶠ[𝓝 s] emModel q := by
  filter_upwards [lt_mem_nhds hs] with t ht using F_eq_emModel hq ht

end Gao
