import Proofs.GuPoint

/-! # A quantitative lower bound for the loss in the gamma weight estimate

The previous exact identity makes the large polynomial step a comparison of two
positive polynomials. The two remaining estimates are just b ≤ n-i and
(n-j+1)(n-i-j+2) ≤ (n+1)(n-i-j+1) for i < j.
-/
namespace GammaULC

set_option maxHeartbeats 1000000

private theorem split_slack (a b E G L M T S p X : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hE : 0 < E) (hG : 0 < G) (hL : 0 < L)
    (hM : b ≤ M) (hT : 0 < T) (hS : 0 < S) (hh : T * (L + 1) ≤ S * L)
    (hx : 2 * p ^ 2 * (b + 1) * E * G * (M + 1) ≤ X) :
    (b + 1) / a * (2 * p^2 / (L * M)) ≤
      S*X / (a*E*b*G*(L+1)*T*(M+1)) := by
  have hm := hb.trans_le hM
  calc
    _ = (2 * p ^ 2 * (b + 1)) / (a * (L * M)) := by ring
    _ ≤ S * (2 * p^2 * (b + 1) * E * G * (M + 1)) /
          (a*E*b*G*(L+1)*T*(M+1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have he := mul_le_mul hh hM hb.le (mul_nonneg hS.le hL.le)
      have he' := mul_le_mul_of_nonneg_left he
        (show 0 ≤ 2*p^2*(b+1)*a*E*G*(M+1) by positivity)
      convert he' using 1 <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hS.le) (by positivity)

theorem quantitative_ineq (i p q r : ℝ) (hi : 0 ≤ i) (hp : 1 ≤ p)
    (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (i + p + q + r + 1) / (i + p + q)
      * ((p + 1) * ef (i + p + q) (i + p + q + r) i / (p + 2 * q + r + 2)
        + (1 - p) * ef (i + p + q) (i + p + q + r) (i + p) / (p + 2 * q + r + 2)
        + 2 * p^2 / ((p + 2*q + r + 1) * (i + 2*p + 2*q + r)))
      ≤ 2 - (i + p + q + r + 1) * (p + q) / ((i + p + q) * (p + q + r + 1))
            * ((i + p + q + 1) * (q + r) / ((i + p + q + r) * (q + 1)))
          - (i + p + q + r + 1) * q / ((i + p + q) * (q + r + 1))
            * ((i + p + q + 1) * (p + q + r) / ((i + p + q + r) * (p + q + 1))) := by
  have hp' : 0 < p := by linarith
  have ha : 0 < i + p + q := by positivity
  rw [mul_add _ (_ + _) (2 * _ ^ 2 / _), ← le_sub_iff_add_le', point_identity i p q r hi hp'.le hq hr ha]
  have hL : 1 ≤ p + 2*q + r + 1 := by linarith
  have hH : (i+p+2*q+r+1) * (p+2*q+r+1 + 1) ≤
      (2*i + 2*p + 2*q + r + 1) * (p+2*q+r+1) := by
    have h := mul_le_mul (show i ≤ i+p-1 by linarith) hL (by norm_num) (by linarith)
    linarith
  rw [show p+2*q+r+2 = p+2*q+r+1 + 1 by ring]
  exact split_slack (i+p+q) (i+p+q+r) (q+r+1) (p+q+r+1) (p+2*q+r+1)
    (i+2*p+2*q+r) (i+p+2*q+r+1) (2*i+2*p+2*q+r+1) p (slackPoly i p q r)
    ha (by positivity) (by positivity) (by positivity) (by positivity)
    (by linarith) (by positivity) (by positivity) hH (slackPoly_lower hi hp'.le hq hr)

end GammaULC
