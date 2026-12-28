import AdjIE
import AdjMoments
import AdjEstimate

namespace Blockwise
namespace AdjProb
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000

variable {n k : ℕ}

def errTerm (S : Finset ℕ) := damping S - 1 + (runsPairs S:ℝ)/2

theorem errTerm_range (S : Finset ℕ) :
    0 ≤ errTerm S ∧ errTerm S ≤ ((runsPairs S * (runsPairs S-1):ℕ):ℝ) := by
  unfold errTerm damping
  generalize runsPairs S = r
  by_cases h : r≤1
  · rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> norm_num
  have hr : (2:ℝ) ≤ r := by exact_mod_cast (show 2≤r by omega)
  have hp : 0 ≤ ((2:ℝ)^r)⁻¹ := by positivity
  have hq : ((2:ℝ)^r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤r),Nat.cast_one]
  constructor <;> nlinarith

theorem first_real (hn : 8≤n) (k : ℕ) :
    (∑ S ∈ choices (n-1) k, (runsPairs S:ℝ)) * ((n:ℝ)-1) =
      ((n-1).choose k:ℝ) * ((k:ℝ)*(k-1)) := by
  have h := first_moment (by omega : 2≤n-1) k
  have he : ((k*(k-1):ℕ):ℝ) = (k:ℝ)*(k-1) := by
    by_cases hk : k=0
    · simp [hk]
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
  rw [←he,show (n:ℝ)-1 = ((n-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]]
  exact_mod_cast h

theorem err_sum (hn : 8≤n) (hk : k<n) :
    err n k = (∑ S ∈ choices (n-1) k, errTerm S)/((n-1).choose k:ℝ) := by
  have ha : (0:ℝ)<(n-1).choose k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hb : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hc : (n:ℝ)-1≠0 := by linarith
  simp only [err,average,errTerm,sum_add_distrib,sum_sub_distrib,sum_const,choices_card,
    nsmul_eq_mul,mul_one,←divide_sum]
  field_simp
  linarith only [first_real hn k]

theorem error_bound (hn : 8≤n) (hk : k<n) : |err n k| ≤ 32*((k:ℝ)+1)^4/(n:ℝ)^2 := by
  have ha : (0:ℝ)<(n-1).choose k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hn' : (0:ℝ)<n := by positivity
  have h₁ := sum_nonneg (s:=choices (n-1) k) (fun S _ => (errTerm_range S).1)
  have h₂ := sum_le_sum (s:=choices (n-1) k) (fun S _ => (errTerm_range S).2)
  rw [err_sum hn hk,abs_of_nonneg (div_nonneg h₁ ha.le),div_le_div_iff₀ ha (by positivity)]
  refine (mul_le_mul_of_nonneg_right h₂ (sq_nonneg (n:ℝ))).trans ?_
  exact_mod_cast second_bound hn k

theorem free_estimate :
    ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, |Q n - Real.exp (-2)| ≤ M/(n:ℝ)^2 := by
  apply AdjEstimate.estimate Q err 32
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Q_formula n hn
  · filter_upwards [eventually_ge_atTop 8] with n hn
    exact fun _ hk => error_bound hn hk

#print axioms free_estimate
end
end AdjProb
end Blockwise

