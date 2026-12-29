import Proofs.GuStrong

/-! # Quantitative lower bound from the two ordered boundary pairs

The rearrangement of sums is adapted from Yufeng Liu's GuGamma.lean
(MIT, see Proofs/LICENSE) through Proofs.GuSum. The new estimate retains
the contributions at (0,1) and (1,0) before dividing the sum by two.
-/
namespace GammaULC
open Finset

private theorem lower_two (Z : ℕ → ℕ → ℝ) {K : ℕ} (hl : 1 < K)
    (hz : ∀ i ∈ range K, ∀ j ∈ range K, 0 ≤ Z i j) :
    Z 0 1 + Z 1 0 ≤ ∑ i ∈ range K, ∑ j ∈ range K, Z i j := by
  have ha : 0 ∈ range K := mem_range.mpr (by omega)
  have hb : 1 ∈ range K := mem_range.mpr hl
  have hc : ({0,1} : Finset ℕ) ⊆ range K := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hc
    (fun i hi _ => sum_nonneg (hz i hi)))
  rw [sum_pair (by decide : (0:ℕ) ≠ 1)]
  exact add_le_add (single_le_sum (hz 0 ha) hb) (single_le_sum (hz 1 hb) ha)

set_option maxHeartbeats 1100000 in
theorem margin_compensated_sum (w w' w'' V : ℕ → ℝ) (K : ℕ) (n c : ℝ)
    (hl : 1 < K) (hv0 : V 0 = 0)
    (hK : ∀ k, K ≤ k + 1 → w k = 0)
    (hP : ∀ i j, i ≤ j → j < K → pairTest w w' w'' V n c i j) :
    c * (V 1 * V 1 * (w 0 * w 1 / n)) ≤
    (∑ k ∈ range K, w k * V k) ^ 2 -
      (∑ k ∈ range K, w' k * V k) * (∑ k ∈ range K, w'' k * V k) := by
  set g := shiftTerm w n with hg
  set f := slopeTerm w n with hf
  -- the shifted sum
  have hS : ∑ i ∈ range K, ∑ j ∈ range K, V i * V j * g i j
      = ∑ i ∈ range K, ∑ j ∈ range K, V (i + 1) * V j * f i j := by
    rcases K with _ | K
    · simp
    rw [sum_range_succ' (fun i => ∑ j ∈ range (K + 1), V i * V j * g i j),
      sum_range_succ (fun i => ∑ j ∈ range (K + 1), V (i + 1) * V j * f i j)]
    have h0 : ∑ j ∈ range (K + 1), V 0 * V j * g 0 j = 0 := by
      refine sum_eq_zero fun j _ => ?_
      simp [hg, shiftTerm, shift]
    have h1 : ∑ j ∈ range (K + 1), V (K + 1) * V j * f K j = 0 := by
      refine sum_eq_zero fun j _ => ?_
      simp [hf, slopeTerm, hK K le_rfl]
    rw [h0, h1]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [hg, hf, shiftTerm, slopeTerm, shift]
    push_cast
    have e1 : (j : ℝ) - (i + 1) + 1 = j - i := by ring
    have e2 : n - ((i : ℝ) + 1) - j + 2 = n - i - j + 1 := by ring
    rw [e1, e2]
    ring
  have hgs : ∑ i ∈ range K, ∑ j ∈ range K, V i * V j * g j i
      = ∑ i ∈ range K, ∑ j ∈ range K, V i * V j * g i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hfs : ∑ i ∈ range K, ∑ j ∈ range K, V (j+1) * V i * f j i
      = ∑ i ∈ range K, ∑ j ∈ range K, V (i+1) * V j * f i j := by rw [sum_comm]
  have hmain : 2 * (c * (V 1 * V 1 * (w 0 * w 1 / n))) ≤
      (∑ i ∈ range K, ∑ j ∈ range K,
        V i * V j * (2 * (w i * w j) - w' i * w'' j - w' j * w'' i))
        + c * (∑ i ∈ range K, ∑ j ∈ range K, V (i+1) * V j * f i j
            + ∑ i ∈ range K, ∑ j ∈ range K, V (j+1) * V i * f j i) -
        c * (∑ i ∈ range K, ∑ j ∈ range K, V i * V j * g i j
            + ∑ i ∈ range K, ∑ j ∈ range K, V i * V j * g j i) := by
    simp only [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    have hall : ∀ i ∈ range K, ∀ j ∈ range K,
        c * (V i * V j * g i j + V i * V j * g j i) ≤
          V i * V j * (2 * (w i * w j) - w' i * w'' j - w' j * w'' i)
            + c * (V (i+1) * V j * f i j + V (j+1) * V i * f j i) := by
      intro i hi j hj
      have ht : pairTest w w' w'' V n c i j := by
        rcases le_total i j with h | h
        · exact hP i j h (mem_range.mp hj)
        · exact (hP j i h (mem_range.mp hi)).swap
      unfold pairTest at ht
      rw [← hg, ← hf] at ht
      convert ht using 1
      ring
    have hf01 : f 0 1 = w 0 * w 1 / n := by simp [hf, slopeTerm]
    refine le_trans ?_ (lower_two _ hl (fun i hi j hj => sub_nonneg.mpr (hall i hi j hj)))
    simp only [hv0, zero_mul, mul_zero, add_zero, zero_add, hf01, sub_zero]
    exact (two_mul _).le
  have hexp : ∑ i ∈ range K, ∑ j ∈ range K,
        V i * V j * (2 * (w i * w j) - w' i * w'' j - w' j * w'' i)
      = 2 * ((∑ k ∈ range K, w k * V k) ^ 2
        - (∑ k ∈ range K, w' k * V k) * (∑ k ∈ range K, w'' k * V k)) := by
    have a1 : (∑ k ∈ range K, w k * V k) ^ 2
        = ∑ i ∈ range K, ∑ j ∈ range K, (w i * V i) * (w j * V j) := by
      rw [sq, sum_mul_sum]
    have a2 : (∑ k ∈ range K, w' k * V k) * (∑ k ∈ range K, w'' k * V k)
        = ∑ i ∈ range K, ∑ j ∈ range K, (w' i * V i) * (w'' j * V j) := by
      rw [sum_mul_sum]
    have a3 : (∑ k ∈ range K, w' k * V k) * (∑ k ∈ range K, w'' k * V k)
        = ∑ i ∈ range K, ∑ j ∈ range K, (w' j * V j) * (w'' i * V i) := by
      rw [a2, sum_comm]
    have : 2 * ((∑ k ∈ range K, w k * V k) ^ 2
        - (∑ k ∈ range K, w' k * V k) * (∑ k ∈ range K, w'' k * V k))
        = 2 * (∑ k ∈ range K, w k * V k) ^ 2
          - (∑ k ∈ range K, w' k * V k) * (∑ k ∈ range K, w'' k * V k)
          - (∑ k ∈ range K, w' k * V k) * (∑ k ∈ range K, w'' k * V k) := by ring
    rw [this, a1]
    nth_rewrite 1 [a2]
    rw [a3]
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hexp, hgs, hS, hfs] at hmain
  linarith

end GammaULC
