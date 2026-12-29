import SlopeBig
import SlopeRatios

/-! The relaxed slope inequality for all allowed parameters. -/
namespace BesselSlope
open BesselGeneral
noncomputable section
set_option maxHeartbeats 3000000

variable (p : Param)


lemma T_step {N k : ℕ} (hk : 1 ≤ k) (hN : k+1 < N) (ht : 3*(N:ℝ)-5 ≤ p.val) :
    T p N (k+1) - T p N k ≤ 1 / (N:ℝ) := by
  have he : (k:ℝ)+(N-k : ℕ) = N := by
    rw [Nat.cast_sub (by omega : k ≤ N)]
    ring
  have h := ratio_step (t:=p.val) (m:=N-k) hk (by omega) (by rw [he]; exact ht)
  rw [show N-k-1=N-(k+1) by omega,he] at h
  exact h

lemma T_large {N i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < N) (ht : 3*(N:ℝ)-5 ≤ p.val) :
    T p N j - T p N i ≤ ((j:ℝ)-i) / N := by
  induction j,hij using Nat.le_induction with
  | base => simp
  | succ j hj' ih =>
    have h := add_le_add (T_step p (by omega) hj ht) (ih (by omega))
    rw [Nat.cast_add,Nat.cast_one]
    convert h using 1 <;> ring

lemma T_small {N i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j < N) (ht : p.val ≤ 3*(N:ℝ)-5) :
    T p N j ≤ 2 ∨ T p N j ≤ T p N i := by
  have hm : 1 ≤ N-j := by omega
  have hm' : (1:ℝ) ≤ (N-j:ℕ) := by exact_mod_cast hm
  by_cases hj' : 3 ≤ j
  · left
    have h3 : (3:ℝ) ≤ j := by exact_mod_cast hj'
    refine ratio_le_two p.property (by omega) hm ?_ (P_large h3 hm')
    rw [Nat.cast_sub hj.le]
    linarith
  have he : j = 2 := by omega
  have he' : i = 1 := by omega
  subst i
  subst j
  rcases le_total p.val 5 with hs | hs
  · left
    refine ratio_le_two p.property (by omega) hm hs ?_
    push_cast
    exact P_two hm'
  · right
    unfold T
    rw [show N-1=N-2+1 by omega]
    exact ratio_two hs hm

lemma T_bound {N i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j < N) :
    ((2:ℝ)*N-i)*(T p N j - T p N i) ≤ 2*((j:ℝ)-i) := by
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hij' : (i:ℝ) < j := by exact_mod_cast hij
  have hj' : (j:ℝ) < N := by exact_mod_cast hj
  have hdiff := sub_nonneg.mpr hij'.le
  have hpos : 0 ≤ (2:ℝ)*N-i := by linarith
  rcases le_total p.val (3*(N:ℝ)-5) with ht | ht
  · rcases T_small p hi hij hj ht with h | h
    · linarith only [T_mono p hi hij.le hj, mul_le_mul_of_nonneg_left h hdiff]
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hpos (sub_nonpos.mpr h)) (by linarith)
  · have hn : (0:ℝ) < N := by linarith
    refine le_trans (mul_le_mul_of_nonneg_left (T_large p hi hij.le hj ht) hpos) ?_
    rw [← mul_div_assoc,div_le_iff₀ hn]
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hdiff]

theorem V_bound {N i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j < N) :
    ((2:ℝ)*N-i) * (V p N i * V p N (j+1) - V p N (i+1) * V p N j)
    ≤ 2 * ((j:ℝ)-i) * V p N i * V p N j := by
  rw [V_succ p hi (by omega),V_succ p (by omega) hj]
  have h := mul_le_mul_of_nonneg_right (T_bound p hi hij hj)
    (mul_nonneg (V_nonneg p N i) (V_nonneg p N j))
  linarith only [h]

end
end BesselSlope
