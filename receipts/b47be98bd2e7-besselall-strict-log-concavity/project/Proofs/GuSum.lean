import Proofs.GuGamma

/-! # The shifted double sum with a compensating term

Adapted from the sum manipulation in Yufeng Liu's GuGamma.lean (MIT, see LICENSE).
The new condition permits losses in the exchange inequality, paid for by
the additional positive term in the pointwise estimate.
-/
namespace GammaULC
open Finset

noncomputable def shiftTerm (w : ℕ → ℝ) (n : ℝ) (i j : ℕ) :=
  (j - i + 1) * shift w i * w j / (n - i - j + 2)

noncomputable def slopeTerm (w : ℕ → ℝ) (n : ℝ) (i j : ℕ) :=
  w i * w j * (j - i) / (n - i - j + 1)

def pairTest (w lo up V : ℕ → ℝ) (n c : ℝ) (i j : ℕ) : Prop :=
  V i * V j * (c * (shiftTerm w n i j + shiftTerm w n j i)) ≤
    V i * V j * (2 * (w i * w j) - lo i * up j - lo j * up i)
      + c * (V (i + 1) * V j * slopeTerm w n i j + V (j + 1) * V i * slopeTerm w n j i)

theorem pairTest.swap {w lo up V : ℕ → ℝ} {n c : ℝ} {i j : ℕ}
    (h : pairTest w lo up V n c i j) : pairTest w lo up V n c j i := by
  unfold pairTest at *
  convert h using 1 <;> ring

set_option maxHeartbeats 600000 in
theorem strict_compensated_sum (w w' w'' V : ℕ → ℝ) (K : ℕ) (n c : ℝ)
    (hl : 1 < K) (hv0 : V 0 = 0) (hv1 : 0 < V 1) (hw0 : 0 < w 0)
    (hw1 : 0 < w 1) (hn : 0 < n) (hc : 0 < c)
    (hK : ∀ k, K ≤ k + 1 → w k = 0)
    (hP : ∀ i j, i ≤ j → j < K → pairTest w w' w'' V n c i j) :
    (∑ k ∈ range K, w' k * V k) * (∑ k ∈ range K, w'' k * V k)
      < (∑ k ∈ range K, w k * V k) ^ 2 := by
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
  have hmain : c * (∑ i ∈ range K, ∑ j ∈ range K, V i * V j * g i j
        + ∑ i ∈ range K, ∑ j ∈ range K, V i * V j * g j i)
      < (∑ i ∈ range K, ∑ j ∈ range K,
        V i * V j * (2 * (w i * w j) - w' i * w'' j - w' j * w'' i))
        + c * (∑ i ∈ range K, ∑ j ∈ range K, V (i+1) * V j * f i j
            + ∑ i ∈ range K, ∑ j ∈ range K, V (j+1) * V i * f j i) := by
    simp only [← sum_add_distrib, mul_sum]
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
    have hh : 0 ∈ range K := mem_range.mpr (by omega)
    refine sum_lt_sum (fun i hi => sum_le_sum (hall i hi)) ⟨0, hh, ?_⟩
    refine sum_lt_sum (hall 0 hh) ⟨1, mem_range.mpr hl, ?_⟩
    have hf01 : f 0 1 = w 0 * w 1 / n := by
      simp [hf, slopeTerm]
    simp only [hv0, zero_mul, mul_zero, add_zero, zero_add, hf01]
    positivity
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
