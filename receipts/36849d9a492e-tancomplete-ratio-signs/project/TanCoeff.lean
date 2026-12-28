import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace TanTail
open Finset
noncomputable section
set_option maxHeartbeats 1200000
variable (A B : ℝ) (c : ℕ → ℝ)
def coeffInv : ℕ → ℝ
  | 0 => 1/A
  | n+1 => (B*coeffInv n - ∑ i ∈ range n, c i * coeffInv (n-1-i))/A
termination_by n => n
decreasing_by all_goals omega
local notation "r" => coeffInv A B c

theorem coeff_start : r 1 = (B/A)/A := by
  rw [coeffInv,coeffInv]
  simp [div_eq_mul_inv]

theorem coeff_bounds (ρ : ℝ) (hA : 0<A) (hp : 0<ρ) (hc : ∀ k, 0≤c k)
    (hs : ∃ T : ℝ, HasSum (fun k => c k * (1/ρ)^(k+2)) T ∧ A-B*(1/ρ)+T ≤ 0) :
    ∀ n : ℕ, 0 < r n ∧ ρ * r n ≤ r (n+1) ∧ A*r (n+1) ≤ B*r n := by
  obtain ⟨T,ht,hs⟩ := hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hr (m : ℕ) (hm : m ≤ n) : 0 < r m := by
      cases m with
      | zero => rw [coeffInv];positivity
      | succ m =>
        have hh := ih m (by omega)
        exact lt_of_lt_of_le (mul_pos hp hh.1) hh.2.1
    have he (i : ℕ) (hi : i ≤ n) : r (n-i) ≤ (1/ρ)^i * r n := by
      induction i with
      | zero => simp
      | succ i h =>
        have hh := (ih (n-(i+1)) (by omega)).2.1
        rw [show n-(i+1)+1=n-i by omega] at hh
        have hx := mul_le_mul_of_nonneg_left (hh.trans (h (by omega))) (show 0 ≤ 1/ρ by positivity)
        rw [←mul_assoc,one_div,inv_mul_cancel₀ hp.ne',one_mul,←mul_assoc,←pow_succ'] at hx
        simpa [one_div] using hx
    have lim : ∑ i ∈ range n, c i * (1/ρ)^(i+1) ≤ B-A*ρ := by
      have hx := ht.summable.sum_le_tsum (range n) (fun i _ => mul_nonneg (hc _) (by positivity))
      rw [ht.tsum_eq] at hx
      calc
        _ = (∑ i ∈ range n, c i * (1/ρ)^(i+2)) * ρ := by
          rw [sum_mul]
          apply sum_congr rfl
          intro i _
          rw [pow_succ _ (i+1)]
          field_simp
        _ ≤ T*ρ := mul_le_mul_of_nonneg_right hx hp.le
        _ ≤ _ := by
          have h' := mul_le_mul_of_nonneg_right hs hp.le
          rw [add_mul,sub_mul,mul_assoc B,one_div,inv_mul_cancel₀ hp.ne',mul_one] at h'
          linarith
    have low : 0 ≤ ∑ i ∈ range n, c i * r (n-1-i) :=
      sum_nonneg fun i _ => mul_nonneg (hc _) (hr _ (by omega)).le
    have high : ∑ i ∈ range n, c i * r (n-1-i) ≤ (B-A*ρ) * r n := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right lim (hr n le_rfl).le)
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      rw [mul_assoc,show n-1-i=n-(i+1) by omega]
      exact mul_le_mul_of_nonneg_left (he (i+1) (mem_range.mp hi)) (hc i)
    refine ⟨hr n le_rfl,?_⟩
    rw [coeffInv,le_div_iff₀ hA,mul_div_cancel₀ _ hA.ne']
    constructor <;> linarith

end
end TanTail

