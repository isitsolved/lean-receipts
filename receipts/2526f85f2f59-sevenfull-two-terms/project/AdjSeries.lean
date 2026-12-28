import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite sums and uniform majorants for the no-adjacencies expansion. -/
noncomputable section
open Filter Real Finset
open scoped Topology
namespace AdjEstimate
set_option maxHeartbeats 3200000

def a (k : ℕ) := (-2:ℝ)^k/k.factorial
def W (k : ℕ) := (4:ℝ)^k/k.factorial

theorem expsum (x : ℝ) : HasSum (fun k : ℕ => x^k/k.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem asum : HasSum a (Real.exp (-2)) := expsum _
theorem wsum : HasSum W (Real.exp 4) := expsum _
theorem wp (k : ℕ) : 0 ≤ W k := by unfold W; positivity

theorem wsumbound (s : Finset ℕ) : ∑ k ∈ s, W k ≤ Real.exp 4 :=
  by
    simpa only [wsum.tsum_eq] using wsum.summable.sum_le_tsum s (fun k _ => wp k)

theorem poly (k : ℕ) : ((k:ℝ)+1)^4 ≤ 100*2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : 5 ≤ k
    · have h : (5:ℝ) ≤ k := by exact_mod_cast hk
      have he := pow_le_pow_left₀ (show 0 ≤ (k:ℝ)+1+1 by positivity)
        (show (k:ℝ)+1+1 ≤ (7/6)*(k+1) by linarith) 4
      rw [Nat.cast_succ, pow_succ (2:ℝ) k]
      rw [mul_pow] at he
      nlinarith [show 0 ≤ ((k:ℝ)+1)^4 by positivity]
    · have hk' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
      rcases hk' with rfl|rfl|rfl|rfl|rfl <;> norm_num

theorem weight (k : ℕ) : |a k| *((k:ℝ)+1)^4 ≤ 100*W k := by
  have hf : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold a W
  rw [abs_div, abs_pow, abs_of_pos hf]
  norm_num
  have h := mul_le_mul_of_nonneg_left (poly k) (show 0 ≤ (2:ℝ)^k by positivity)
  field_simp
  rw [show (4:ℝ)^k = 2^k*2^k by rw [← mul_pow]; norm_num]
  linear_combination h

theorem boundary (k : ℕ) :
    |a k| ≤ (100*Real.exp 4)/((k:ℝ)+1)^2 := by
  have h := wsumbound {k}
  rw [Finset.sum_singleton] at h
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ |a k| *((k:ℝ)+1)^4 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by simp) (by decide)) (abs_nonneg _)
    _ ≤ _ := (weight k).trans (by linarith)

theorem truncation (n : ℕ) (hn : 0 < n) :
    |(∑ k ∈ range n, a k) - Real.exp (-2)| ≤ 100*Real.exp 4/(n:ℝ)^2 := by
  have hlim := (tendsto_const_nhds (x := ∑ k ∈ range n, a k) |>.sub asum.tendsto_sum_nat).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop n] with j hj
  rw [abs_sub_comm, ← sum_range_add_sum_Ico _ hj, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  calc
    _ ≤ ∑ k ∈ Finset.Ico n j, 100 * W k := by
      apply Finset.sum_le_sum
      intro k hk
      have h : (n:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      have h₁ : (n:ℝ)^2 ≤ ((k:ℝ)+1)^4 :=
        (pow_le_pow_left₀ (by positivity) (by linarith : (n:ℝ) ≤ (k:ℝ)+1) 2).trans
          (pow_le_pow_right₀ (by simp) (by decide))
      exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans (weight k)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (wsumbound _) (by norm_num)

theorem a_step (n : ℕ) : ((n:ℝ)+1)*a (n+1) = -2*a n := by
  unfold a
  have hf : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp

theorem cancellation (n : ℕ) :
    ∑ k ∈ range (n+1), a k * ((k:ℝ)*(k+1)/2) = (n:ℝ)*a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    linear_combination (n:ℝ)/2 * a_step n

end AdjEstimate

