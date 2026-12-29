import Proofs.GuGap
import Proofs.GuMain

/-! # The strict-pair estimate for the normalized weights

The reduction to rational functions here is adapted from the corresponding step
in Yufeng Liu's GuMain.lean (MIT, see LICENSE).
-/

namespace GammaULC
open Finset Nat
set_option maxHeartbeats 1500000

theorem interior_estimate {A B i j : ℕ} (hAB : A ≤ B) (hij : i < j) (hj : j < A + 2) :
    ((B : ℝ) + 2) / (A + 1) *
      ((j - i + 1) * shift (wt (A + 1) (B + 1)) i * wt (A + 1) (B + 1) j
          / ((A : ℝ) + B + 2 - i - j + 2)
        + (i - j + 1) * shift (wt (A + 1) (B + 1)) j * wt (A + 1) (B + 1) i
          / ((A : ℝ) + B + 2 - i - j + 2)
        + wt (A + 1) (B + 1) i * wt (A + 1) (B + 1) j *
            (2 * ((j : ℝ)-i)^2 / (((A : ℝ)+B+2-i-j+1) * ((A : ℝ)+B+2-i))))
      ≤ 2 * (wt (A + 1) (B + 1) i * wt (A + 1) (B + 1) j)
        - wt A (B + 2) i * wt (A + 2) B j - wt A (B + 2) j * wt (A + 2) B i := by
  have h := hj
  · have hij' := hij.le
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hij'
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 h)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hAB
    have hA : (A : ℝ) + 1 = i + p + q := by exact_mod_cast hq
    rw [ratio_shift (by omega) (by omega), ratio_shift (by omega) (by omega),
      ratio_down (k := i) hAB (by omega), ratio_down (k := i + p) hAB (by omega),
      ratio_up (k := i) (by omega) (by omega), ratio_up (k := i + p) (by omega) (by omega)]
    have hp : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hr := quantitative_ineq i p q r (by positivity) hp (by positivity) (by positivity)
    have hw : 0 ≤ wt (A + 1) (A + r + 1) i * wt (A + 1) (A + r + 1) (i + p) :=
      mul_nonneg (wt_nonneg _ _ _) (wt_nonneg _ _ _)
    have hm := mul_le_mul_of_nonneg_left hr hw
    have hA' : (A : ℝ) = i + p + q - 1 := by linarith
    push_cast
    generalize wt (A + 1) (A + r + 1) i = x at hm ⊢
    generalize wt (A + 1) (A + r + 1) (i + p) = y at hm ⊢
    rw [hA']
    rw [show (i : ℝ) + p + q - 1 + 1 = i + p + q by ring,
      show (i : ℝ) + p + q - 1 + r + 1 = i + p + q + r by ring,
      show (i : ℝ) + p + q - 1 + r + 2 = i + p + q + r + 1 by ring,
      show (i : ℝ) + p + q - 1 + 2 = i + p + q + 1 by ring,
      show (i : ℝ) + p + q - 1 + (i + p + q - 1 + r) + 2 - i - (i + p) + 2
        = p + 2 * q + r + 2 by ring,
      show (i : ℝ) + p + q - 1 + (i + p + q - 1 + r) + 2 - i - (i + p) + 1
        = p + 2 * q + r + 1 by ring,
      show (i : ℝ) + p + q - 1 + (i + p + q - 1 + r) + 2 - i
        = i + 2 * p + 2 * q + r by ring,
      show (i : ℝ) + p - i + 1 = p + 1 by ring, show (i : ℝ) - (i + p) + 1 = 1 - p by ring,
      show (i : ℝ) + p + q - i = p + q by ring, show (i : ℝ) + p + q - (i + p) = q by ring,
      show (i : ℝ) + p + q + r + 1 - i = p + q + r + 1 by ring,
      show (i : ℝ) + p + q + r + 1 - (i + p) = q + r + 1 by ring,
      show (i : ℝ) + p + q + r - i = p + q + r by ring,
      show (i : ℝ) + p + q + r - (i + p) = q + r by ring,
      show (i : ℝ) + p + q + 1 - i = p + q + 1 by ring,
      show (i : ℝ) + p + q + 1 - (i + p) = q + 1 by ring,
      show (i : ℝ) + p - i = p by ring]
    refine le_trans (le_of_eq ?_) (hm.trans (le_of_eq ?_)) <;> ring

end GammaULC
