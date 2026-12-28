import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

noncomputable section
open Filter Topology Real Finset
namespace TanTail

def L (j : ℕ) : ℝ := 1 / (2*(j:ℝ)+1)^2

lemma L_pos (j : ℕ) : 0 < L j := by unfold L; positivity

lemma L_zero : L 0 = 1 := by norm_num [L]

lemma L_le (j : ℕ) : L (j+1) ≤ 1/9 := by
  unfold L
  push_cast
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

def delta (n : ℕ) : ℝ := ∑' j : ℕ, L (j+1)^(n+1)
def a (n : ℕ) : ℝ := (2*(n:ℝ)+1)*(1 + delta n)
def c (n k : ℕ) : ℝ := a (n+k+2) - 2*a (n+k+1) + a (n+k)
def B (n : ℕ) : ℝ := 2 * a n - a (n+1)
def rho (n : ℕ) : ℝ := if n = 1 then 1/4 else ((n:ℝ)-1)/n


lemma delta_sum (n : ℕ) : Summable (fun j => L (j+1)^(n+1)) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine Summable.of_nonneg_of_le (fun j => pow_nonneg (L_pos _).le _) (fun j => ?_) h
  calc
    _ ≤ L (j+1) ^ 1 := pow_le_pow_of_le_one (L_pos _).le ((L_le _).trans (by norm_num)) (by omega)
    _ ≤ 1/((↑(j+1) : ℝ)^2) := by
      rw [pow_one, L]
      push_cast
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) j]

lemma odd_sum (n : ℕ) : HasSum (fun j => L j^(n+1)) (1 + delta n) := by
  have h := (hasSum_nat_add_iff (f := fun j => L j ^ (n+1)) 1).1 (delta_sum n).hasSum
  simpa [delta, L_zero, add_comm] using h

lemma delta_nonneg (n : ℕ) : 0 ≤ delta n := tsum_nonneg fun _ => pow_nonneg (L_pos _).le _

lemma a_pos (n : ℕ) : 0 < a n := by
  have := delta_nonneg n
  unfold a
  positivity

lemma delta_step (n : ℕ) : delta (n+1) ≤ 1/9 * delta n := by
  unfold delta
  rw [← tsum_mul_left]
  refine (delta_sum (n+1)).tsum_le_tsum (fun j => ?_) ((delta_sum n).mul_left _)
  rw [pow_succ, mul_comm]
  exact mul_le_mul_of_nonneg_right (L_le j) (pow_nonneg (L_pos _).le _)

lemma delta_one : delta 1 ≤ 1/40 := by
  let f : ℕ → ℝ := fun i => 1/((i:ℝ)+1)
  have hs : HasSum (fun j => f j - f (j+1)) 1 := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (by
      intro j
      apply sub_nonneg.mpr
      unfold f
      push_cast
      gcongr
      linarith) _).mpr
    simp_rw [sum_range_sub']
    simpa [f] using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht := hs.mul_left (1/40)
  rw [mul_one] at ht
  rw [← ht.tsum_eq]
  refine (delta_sum 1).tsum_le_tsum (fun j => ?_) ht.summable
  unfold f L
  push_cast
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hx : 2 ≤ ((j:ℝ)+1)*(j+1+1) := by nlinarith
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ ((j:ℝ)+1)*(j+1+1) by positivity)]

lemma delta_bound (n : ℕ) (hn : 0 < n) : (2*(n:ℝ)+1)*(n+2)*delta n < 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num; linarith [delta_one]
  | succ n hn ih =>
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h := mul_le_mul_of_nonneg_left (delta_step n)
      (show 0 ≤ (2*(↑(n+1):ℝ)+1)*(↑(n+1)+2) by positivity)
    push_cast at h ⊢
    have hu : (2*((n:ℝ)+1)+1)*(n+1+2)*(1/9) ≤ (2*(n:ℝ)+1)*(n+2) := by nlinarith
    exact h.trans_lt (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right hu (delta_nonneg n)).trans_lt ih)

lemma rho_pos (n : ℕ) (hn : 0 < n) : 0 < rho n := by
  unfold rho
  split
  · norm_num
  · have : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    exact div_pos (by linarith) (by linarith)

lemma rho_lt (n : ℕ) (hn : 0 < n) : rho n < 1 := by
  unfold rho
  split
  · norm_num
  · exact (div_lt_one (by positivity : (0:ℝ) < n)).2 (by linarith)

lemma B_bound (n : ℕ) (hn : 0 < n) : (2 - rho n)*B n < a n := by
  have he := delta_nonneg (n+1)
  unfold rho
  split
  · subst n
    norm_num [a, B] at *
    linarith [delta_one]
  · have h := delta_bound n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold B a
    push_cast
    field_simp
    nlinarith only [h, he, mul_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)*(2*(n+1)+1)) he]

lemma c_nonneg (n : ℕ) (hn : 0 < n) (k : ℕ) : 0 ≤ c n k := by
  have he := delta_nonneg (n+k+2)
  have h := delta_step (n+k)
  have h0 := delta_nonneg (n+k)
  have h1 : (1:ℝ) ≤ (n+k:ℕ) := by exact_mod_cast (show 1 ≤ n+k by omega)
  unfold c a
  push_cast at h1 ⊢
  nlinarith only [mul_nonneg (by positivity : 0 ≤ 2*((n:ℝ)+k+2)+1) he,
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*((n:ℝ)+k+1)+1),
    mul_le_mul_of_nonneg_right h1 h0, h0]

end TanTail

