import Gao.BaseCase
import Gao.CurvatureRoot
import Gao.Lower
import Gao.Parameter

/-! Sharp parameter ranges on the open unit interval.
All of the statements in this module concern the function defined in Gao.Function. -/

open Set Real
noncomputable section
namespace Gao

theorem curvature_threshold :
    ∃ Q ∈ Ioo (exp 1) 3, ∀ q > 0,
      (deriv (deriv (F q)) 0 = 0 ↔ q = Q) ∧
      (StrictConvexOn ℝ (Ioo 0 1) (F q) ↔ q ≤ Q) := by
  obtain ⟨Q, hQ, _, hz, hc⟩ := emCurvature_threshold
  refine ⟨Q, hQ, ?_⟩
  intro q hq
  rw [F_convex_iff hq]
  rcases le_or_gt 1 q with h | h
  · rw [deriv2_F_zero h]
    exact ⟨hz q h, hc q h⟩
  · have he := h.trans (one_lt_two.trans exp_one_gt_two)
    have hp := curvature_positive hq he.le
    exact ⟨iff_of_false hp.ne' (he.trans hQ.1).ne, iff_of_true hp.le (he.trans hQ.1).le⟩

theorem chord_threshold :
    ∃ U ∈ Ioo (3 : ℝ) 4, ∀ q > 0,
      (F q 1 - F q 0 = deriv (F q) 0 ↔ q = U) ∧
      ((∀ s ∈ Ioo (0 : ℝ) 1, F q s < chord (F q) s) ↔ q ≤ U) ∧
      (∀ g, IsLeastAffineMajorant (F q) g ↔ g = chord (F q) ∧ q ≤ U) ∧
      ((¬ ∃ g, IsLeastAffineMajorant (F q) g) ↔ U < q) :=
  upper_family_threshold (fun q _ => F_diff_unit q) (fun _ h => deriv_strictConvex h)
    (fun _ h => upperGap_eq_endpointGap (F_at_zero h) (F_at_one h) (deriv_F_zero h))

/-- Lemma 3. The closed-interval minimum is positive. -/
theorem B_one_pos : 0 < lowerMin F 1 :=
  (lowerMin_pos_iff (fun s hs => (F_diff_unit 1 s hs).continuousAt.continuousWithinAt)).mpr
    F_one_above

theorem B_continuous : ContinuousOn (lowerMin F) (Ioi 0) :=
  lowerMin_continuousOn F_joint_continuous

theorem B_strictAnti : StrictAntiOn (lowerMin F) (Ioi 0) :=
  lowerMin_strictAntiOn
    (fun q _ s hs => (F_diff_unit q s hs).continuousAt.continuousWithinAt)
    (fun _ hs => F_param_strictAnti hs)

theorem diagonal_threshold :
    ∃ L ∈ Ioo (1:ℝ) (eulerMascheroniConstant + 1/2),
      (∀ q > 0, lowerMin F q = 0 ↔ q = L) ∧
      (∀ s ∈ Icc (0:ℝ) 1, s ≤ F L s) ∧
      (∃! s, s ∈ Ioo (0:ℝ) 1 ∧ F L s = s ∧ deriv (F L) s = 1) ∧
      (∀ q > 0, (∀ s ∈ Ioo (0:ℝ) 1, s < F q s) ↔ q < L) := by
  let b := eulerMascheroniConstant + 1/2
  have hb : b ∈ Ioo (1:ℝ) 2 := gamma_half_mem
  have hp := zero_lt_one.trans hb.1
  have hc : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc 1 b ×ˢ Icc 0 1) :=
    F_joint_continuous.mono (fun _ h => ⟨zero_lt_one.trans_le h.1.1, h.2⟩)
  have h0 : F b 0 = 0 := by rw [F_at_zero hp]; exact sub_self b
  have hd : deriv (F b) 0 < 1 := by
    rw [deriv_F_zero hp]
    exact (endpointSlope_bounds (Ioo_subset_Icc_self hb)).2
  have he : ∀ q ∈ Ioo 1 b, 0 < F q 0 ∧ 1 < F q 1 := by
    intro q hq
    have hqp := zero_lt_one.trans hq.1
    rw [F_at_zero hqp, F_at_one hqp]
    exact ⟨sub_pos.mpr hq.2, gamma_sub_psi_gt_one hq.1 hq.2.le⟩
  have hv : ∀ q ∈ Ioo 1 b, StrictConvexOn ℝ (Ioo 0 1) (F q) := by
    intro q hq
    exact (convex_to_e (zero_lt_one.trans hq.1)
      ((hq.2.trans hb.2).trans exp_one_gt_two).le).subset Ioo_subset_Icc_self (convex_Ioo _ _)
  obtain ⟨L, hL, hz, hge, ht, hlow⟩ := lower_threshold hb.1 hc
    (fun _ hs => F_param_strictAnti (Ioo_subset_Icc_self hs)) F_one_above h0
    (F_diff_unit b 0 (left_mem_Icc.mpr zero_le_one)).hasDerivAt hd he hv
    (fun q _ s hs => (F_diff_unit q s (Ioo_subset_Icc_self hs)).differentiableWithinAt)
  refine ⟨L, hL, ?_, hge, ht, hlow⟩
  intro q hq
  exact ⟨fun h => B_strictAnti.injOn hq (zero_lt_one.trans hL.1) (h.trans hz.symm),
    fun h => h.symm ▸ hz⟩

/-- Theorem 1. The bounds 3 < U < 4 strengthen U > Q. The equalities
characterizing the three thresholds are stated on the whole positive axis. -/
theorem gao :
    ∃ L Q U : ℝ,
      1 < L ∧ L < eulerMascheroniConstant + 1/2 ∧
      eulerMascheroniConstant + 1/2 < exp 1 ∧ exp 1 < Q ∧ Q < 3 ∧ 3 < U ∧ U < 4 ∧
      (∃! s, s ∈ Ioo (0:ℝ) 1 ∧ F L s = s ∧ deriv (F L) s = 1) ∧
      ∀ q > 0,
        StrictMonoOn (F q) (Ioo 0 1) ∧
        ((∀ s ∈ Ioo (0:ℝ) 1, s < F q s) ↔ q < L) ∧
        (StrictConvexOn ℝ (Ioo 0 1) (F q) ↔ q ≤ Q) ∧
        ((∀ s ∈ Ioo (0:ℝ) 1, F q s < chord (F q) s) ↔ q ≤ U) ∧
        (∀ g, IsLeastAffineMajorant (F q) g ↔ g = chord (F q) ∧ q ≤ U) ∧
        ((¬ ∃ g, IsLeastAffineMajorant (F q) g) ↔ U < q) ∧
        (lowerMin F q = 0 ↔ q = L) ∧
        (deriv (deriv (F q)) 0 = 0 ↔ q = Q) ∧
        (F q 1 - F q 0 = deriv (F q) 0 ↔ q = U) := by
  obtain ⟨L, hL, hz, _, ht, hl⟩ := diagonal_threshold
  obtain ⟨Q, hQ, hc⟩ := curvature_threshold
  obtain ⟨U, hU, hu⟩ := chord_threshold
  refine ⟨L, Q, U, hL.1, hL.2, gamma_half_mem.2.trans exp_one_gt_two,
    hQ.1, hQ.2, hU.1, hU.2, ht, ?_⟩
  intro q hq
  obtain ⟨hD, hconv⟩ := hc q hq
  obtain ⟨hA, hch, hleast, hnone⟩ := hu q hq
  exact ⟨F_strictMono hq, hl q hq, hconv, hch, hleast, hnone, hz q hq, hD, hA⟩

end Gao
