import Proofs.GuInterior
import Proofs.GuSum

/-! # Payment for a possible increase in consecutive quotients -/
namespace GammaULC

set_option maxHeartbeats 850000

private theorem absorb (x y t w d L M c D G : ℝ)
    (hx : 0 ≤ x) (hw : 0 ≤ w) (hd : 0 ≤ d) (hL : 0 < L) (hM : 0 < M)
    (hc : 0 ≤ c) (hs : M * (t - y) ≤ 2 * d * x)
    (hp : c * (G + w * (2 * d^2 / (L*M))) ≤ D) :
    x * (c * G) ≤ x * D + c * (y * (w*d/L) + t * (w*(-d)/L)) := by
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ c * w * d / (L*M) by positivity)
  have hq : 0 ≤ x * (c * (w * (2 * d^2 / (L*M)))) +
      c * (y * (w*d/L) + t * (w*(-d)/L)) := by
    rw [← sub_nonneg] at hh
    convert hh using 1
    field_simp
    ring
  linarith only [hq, mul_le_mul_of_nonneg_left hp hx]

/-- A ratio-slope condition, without a division by a possibly zero entry. -/
def Slope (n : ℕ) (V : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i < j → 2*j ≤ n →
    ((n:ℝ)-i) * (V i * V (j+1) - V (i+1) * V j) ≤ 2 * ((j:ℝ)-i) * V i * V j

theorem compensated_pair {A B i j : ℕ} (hAB : A ≤ B) (hij : i ≤ j) (hj : j < A + 3)
    (V : ℕ → ℝ) (hV : ∀ k, 0 ≤ V k) (he : Slope (A+B+2) V) :
    pairTest (wt (A+1) (B+1)) (wt A (B+2)) (wt (A+2) B) V
      ((A:ℝ)+B+2) (((B:ℝ)+2)/(A+1)) i j := by
  unfold pairTest slopeTerm shiftTerm
  have vprod := mul_nonneg (hV i) (hV j)
  rw [show (A:ℝ)+B+2-j-i+2 = A+B+2-i-j+2 by ring,
      show (A:ℝ)+B+2-j-i+1 = A+B+2-i-j+1 by ring]
  by_cases good : i < j ∧ j < A + 2
  · have h := interior_estimate hAB good.1 good.2
    have hh := he i j good.1 (by omega)
    push_cast at hh
    have dij : (i:ℝ) < j := by exact_mod_cast good.1
    have dja : (j:ℝ) < A+2 := by exact_mod_cast good.2
    have djb : (j:ℝ) ≤ B+1 := by exact_mod_cast (show j ≤ B+1 by omega)
    have dia : (i:ℝ) ≤ A := by exact_mod_cast (show i ≤ A by omega)
    have hd : 0 < (A:ℝ)+B+2-i-j+1 := by linarith
    have hm : 0 < (A:ℝ)+B+2-i := by linarith
    have h' := absorb (V i * V j) (V (i+1) * V j) (V (j+1) * V i)
      (wt (A+1) (B+1) i * wt (A+1) (B+1) j) ((j:ℝ)-i) _ _ _ _ _
      vprod (mul_nonneg (wt_nonneg _ _ _) (wt_nonneg _ _ _))
      (by linarith) hd hm (by positivity) (by linarith only [hh]) h
    convert h' using 1
    ring
  · have pw := mul_le_mul_of_nonneg_left (point_le hAB hij hj) vprod
    rcases (show i = j ∨ j = A+2 by omega) with hd | ht
    · subst j
      simpa only [sub_self, mul_zero, zero_div, add_zero] using pw
    · have hz : wt (A+1) (B+1) j = 0 := wt_zero_left (by omega)
      simpa only [hz, zero_mul, mul_zero, zero_div, add_zero] using pw

end GammaULC
