import Gao.EM
import Gao.Curve
import Gao.Chord
import Gao.Stirling
import Gao.Upper

/-! Unconditional shape results for Gao's actual function. -/
open Set Real
noncomputable section
namespace Gao

variable {q s : ℝ}

theorem deriv_F_zero (hq : 0 < q) :
    deriv (F q) 0 = log (Gamma q) - 1/2 * log (2*π) + π^2/6 :=
  deriv_F_zero_of_em (fun _ h => F_em_eventually h neg_one_lt_zero) hq

theorem deriv2_F_zero (hq : 1 ≤ q) :
    deriv (deriv (F q)) 0 = deriv (deriv (emModel q)) 0 :=
  (F_em_eventually hq neg_one_lt_zero).deriv.deriv_eq

/-- Lemma 2, on the entire closed interval including both endpoints. -/
theorem third_positive (hq : 0 < q) (hs : s ∈ Icc (0:ℝ) 1) :
    0 < deriv (deriv (deriv (F q))) s := by
  refine deriv3_F_pos_of_base (hs.2.trans_lt one_lt_two) ?_ hq
  intro u hu
  rw [(F_em_eventually hu.1 (neg_one_lt_zero.trans_le hs.1)).deriv.deriv.deriv_eq]
  exact emModel_deriv3_pos hu hs

theorem second_strictMono (hq : 0 < q) :
    StrictMonoOn (deriv (deriv (F q))) (Icc 0 1) :=
  strictMonoOn_deriv2_of_third
    (fun _ hx => (analyticAt_F_unit q hx).deriv.deriv.continuousAt.continuousWithinAt)
    (fun _ hx => third_positive hq (Ioo_subset_Icc_self hx))

theorem deriv_strictConvex (hq : 0 < q) :
    StrictConvexOn ℝ (Icc 0 1) (deriv (F q)) :=
  strictConvexOn_deriv_of_third
    (fun _ hx => (analyticAt_F_unit q hx).deriv.continuousAt.continuousWithinAt)
    (fun _ hx => third_positive hq (Ioo_subset_Icc_self hx))

theorem F_diff_unit (q : ℝ) : ∀ s ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ (F q) s :=
  fun _ hs => (analyticAt_F_unit q hs).differentiableAt

theorem F_convex_iff (hq : 0 < q) :
    StrictConvexOn ℝ (Ioo 0 1) (F q) ↔ 0 ≤ deriv (deriv (F q)) 0 :=
  strictConvexOn_unit_iff (F_diff_unit q)
    (fun _ hs => (analyticAt_F_unit q hs).deriv.differentiableAt) (second_strictMono hq)

theorem F_chord_iff (hq : 0 < q) :
    (∀ s ∈ Ioo (0:ℝ) 1, F q s < chord (F q) s) ↔ deriv (F q) 0 ≤ F q 1 - F q 0 :=
  chord_iff (F_diff_unit q) (deriv_strictConvex hq)

theorem curvature_positive (hq : 0 < q) (ht : q ≤ exp 1) :
    0 < deriv (deriv (F q)) 0 := by
  rcases le_or_gt 1 q with h | h
  · rw [deriv2_F_zero h]
    exact emModel_deriv2_pos ⟨h, ht⟩
  · have hu : q+1 ∈ Icc (1:ℝ) (exp 1) := ⟨by linarith, by linarith [exp_one_gt_two]⟩
    have hd := emModel_deriv2_pos hu
    rw [← deriv2_F_zero hu.1, deriv2_F_shift hq (by norm_num), neg_zero,
      Real.rpow_zero, mul_one] at hd
    linarith [sq_nonneg (log q)]

theorem convex_to_e (hq : 0 < q) (ht : q ≤ exp 1) :
    StrictConvexOn ℝ (Icc 0 1) (F q) :=
  strictConvexOn_unit_of_deriv2_zero_nonneg (F_diff_unit q) (second_strictMono hq)
    (curvature_positive hq ht).le

theorem first_positive (hq : 0 < q) (hs : s ∈ Icc (0:ℝ) 1) :
    0 < deriv (F q) s := by
  refine deriv_F_pos_of_base (hs.2.trans_lt one_lt_two) ?_ hq
  intro u hu
  have hp := zero_lt_one.trans_le hu.1
  refine deriv_pos_of_strictConvexOn_unit (F_diff_unit u)
    (convex_to_e hp (hu.2.trans exp_one_gt_two.le)) ?_ s hs
  rw [deriv_F_zero hp]
  exact (endpointSlope_bounds hu).1

/-- The first assertion holds for every positive real parameter. -/
theorem F_strictMono_closed (hq : 0 < q) : StrictMonoOn (F q) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun s hs => (F_diff_unit q s hs).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  exact fun _ hs => first_positive hq (Ioo_subset_Icc_self hs)

theorem F_strictMono (hq : 0 < q) : StrictMonoOn (F q) (Ioo 0 1) :=
  (F_strictMono_closed hq).mono Ioo_subset_Icc_self

end Gao
