import RCountDefs
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! An integer discrepancy estimate on powers of five implies natural density one third. -/
namespace FiveHan

theorem density_of (h : ∀ N k : ℕ, N < 5^k →
    3 * upperCount N + 8 ≤ N + 8 * 2^k ∧ N + 8 ≤ 3 * upperCount N + 8 * 2^k) :
    Filter.Tendsto (fun N : ℕ => (upperCount N : ℝ) / (N : ℝ))
      Filter.atTop (nhds ((1:ℝ)/3)) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε * 3 / 16 by positivity) (show (2 : ℝ) / 5 < 1 by norm_num)
  refine ⟨5^j, ?_⟩
  intro N hN
  let k := Nat.log 5 N
  have hpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hR : 0 < (N : ℝ) := Nat.cast_pos.mpr hpos
  have hjk : j ≤ k := Nat.le_log_of_pow_le (by decide) hN
  have hkN : (5 : ℝ)^k ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 5 hpos.ne'
  have hk : ((2 : ℝ) / 5)^k < ε * 3 / 16 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk) hj
  rw [div_pow, div_lt_iff₀ (by positivity)] at hk
  have hsmall : (2 : ℝ)^k < (ε * 3 / 16) * N :=
    hk.trans_le (mul_le_mul_of_nonneg_left hkN (by positivity))
  obtain ⟨hu, hl⟩ := h N (k + 1) (Nat.lt_pow_succ_log_self (by decide) N)
  have hu' : 3 * (upperCount N : ℝ) + 8 ≤ N + 8 * (2 : ℝ)^(k+1) := by
    exact_mod_cast hu
  have hl' : (N : ℝ) + 8 ≤ 3 * (upperCount N : ℝ) + 8 * (2 : ℝ)^(k+1) := by
    exact_mod_cast hl
  rw [pow_succ] at hu' hl'
  rw [Real.dist_eq, div_sub_div _ _ hR.ne' (by norm_num), abs_div,
    abs_of_pos (show 0 < (N : ℝ) * 3 by positivity), div_lt_iff₀ (by positivity), abs_lt]
  constructor
  · linarith only [hl', hsmall]
  · linarith only [hu', hsmall]

end FiveHan
