import Proofs.GuWeight

/-!
# The pointwise inequality for the gamma weights
-/

/- Adapted by ZMD Math Lab from Yufeng Liu's GuPoint.lean (MIT, see LICENSE).
The exact identity is exposed for reuse, with an additional lower bound. -/
namespace GammaULC
open Finset
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

noncomputable def slackPoly (i p q r : ℝ) : ℝ :=
    (i * (i * (p * (p * (p * (q * 4 + (r * 4 + 4)) + (q * (q * 4 + (r * 8 + 10)) + (r * (r * 3 + 9) +
    6))) + (q * (q * 6 + (r * 6 + 8)) + (r * (r * 1 + 3) + 2))) + (q * (q * (q * 4 + (r * 6 + 8)) + (r *
    (r * 2 + 6) + 4)))) + (p * (p * (p * (p * (q * 8 + (r * 8 + 8)) + (q * (q * 16 + (r * 32 + 32)) + (r
    * (r * 13 + 29) + 16))) + (q * (q * (q * 8 + (r * 24 + 36)) + (r * (r * 20 + 54) + 38)) + (r * (r *
    (r * 5 + 19) + 24) + 10))) + (q * (q * (q * 20 + (r * 30 + 38)) + (r * (r * 12 + 32) + 20)) + (r *
    (r * (r * 1 + 4) + 5) + 2))) + (q * (q * (q * (q * 8 + (r * 16 + 20)) + (r * (r * 10 + 26) + 16)) +
    (r * (r * (r * 2 + 8) + 10) + 4))))) + (p * (p * (p * (p * (p * (q * 4 + (r * 4 + 4)) + (q * (q * 12
    + (r * 24 + 22)) + (r * (r * 10 + 20) + 10))) + (q * (q * (q * 12 + (r * 36 + 36)) + (r * (r * 31 +
    61) + 32)) + (r * (r * (r * 8 + 24) + 24) + 8))) + (q * (q * (q * (q * 4 + (r * 16 + 22)) + (r * (r
    * 21 + 49) + 32)) + (r * (r * (r * 11 + 35) + 40) + 16)) + (r * (r * (r * (r * 2 + 8) + 12) + 8) +
    2))) + (q * (q * (q * (q * 4 + (r * 8 + 10)) + (r * (r * 5 + 13) + 8)) + (r * (r * (r * 1 + 4) + 5)
    + 2))))))

theorem slackPoly_nonneg {i p q r : ℝ} (hi : 0 ≤ i) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) : 0 ≤ slackPoly i p q r := by unfold slackPoly; positivity

theorem slackPoly_lower {i p q r : ℝ} (hi : 0 ≤ i) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    2 * p^2 * (i + p + q + r + 1) * (q + r + 1) * (p + q + r + 1) *
      (i + 2*p + 2*q + r + 1) ≤ slackPoly i p q r := by
  rw [← sub_nonneg]
  have he : slackPoly i p q r - 2 * p^2 * (i + p + q + r + 1) * (q + r + 1) *
      (p + q + r + 1) * (i + 2*p + 2*q + r + 1) =
    (i * (i * (p * (p * (p * (q * 2 + (r * 2 + 2)) + (q * (q * 2 + (r * 4 + 6)) + (r * (r * 1 + 5) +
    4))) + (q * (q * 6 + (r * 6 + 8)) + (r * (r * 1 + 3) + 2))) + (q * (q * (q * 4 + (r * 6 + 8)) + (r *
    (r * 2 + 6) + 4)))) + (p * (p * (p * (p * (q * 2 + (r * 2 + 2)) + (q * (q * 4 + (r * 10 + 10)) + (r
    * (r * 3 + 9) + 6))) + (q * (q * (q * 2 + (r * 8 + 20)) + (r * (r * 6 + 26) + 24)) + (r * (r * (r *
    1 + 7) + 12) + 6))) + (q * (q * (q * 20 + (r * 30 + 38)) + (r * (r * 12 + 32) + 20)) + (r * (r * (r
    * 1 + 4) + 5) + 2))) + (q * (q * (q * (q * 8 + (r * 16 + 20)) + (r * (r * 10 + 26) + 16)) + (r * (r
    * (r * 2 + 8) + 10) + 4))))) + (p * (p * (p * (p * (q * (r * 2)) + (q * (q * (r * 4 + 4) + (r * (r *
    3 + 5) + 4)))) + (q * (q * (q * (r * 2 + 8) + (r * (r * 3 + 13) + 14)) + (r * (r * (r * 1 + 5) + 10)
    + 6)))) + (q * (q * (q * (q * 4 + (r * 8 + 10)) + (r * (r * 5 + 13) + 8)) + (r * (r * (r * 1 + 4) +
    5) + 2)))))) := by
    unfold slackPoly
    ring
  rw [he]
  positivity

theorem point_identity (i p q r : ℝ) (hi : 0 ≤ i) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (ha : 0 < i + p + q) :
    2 - (i + p + q + r + 1) * (p + q) / ((i + p + q) * (p + q + r + 1))
            * ((i + p + q + 1) * (q + r) / ((i + p + q + r) * (q + 1)))
          - (i + p + q + r + 1) * q / ((i + p + q) * (q + r + 1))
            * ((i + p + q + 1) * (p + q + r) / ((i + p + q + r) * (p + q + 1)))
        - (i + p + q + r + 1) / (i + p + q)
      * ((p + 1) * ef (i + p + q) (i + p + q + r) i / (p + 2 * q + r + 2)
        + (1 - p) * ef (i + p + q) (i + p + q + r) (i + p) / (p + 2 * q + r + 2))
      = ((2*i + 2*p + 2*q + r + 1)*(slackPoly i p q r))
        / ((i + p + q) * (q + r + 1) * (i + p + q + r) * (p + q + r + 1) * (p + 2 * q + r + 2)
          * (i + p + 2 * q + r + 1) * (i + 2 * p + 2 * q + r + 1)) := by
    have hb : 0 < i + p + q + r := by linarith
    unfold ef
    rw [show i + p + q + (i + p + q + r) - 2 * i + 2 = 2 * p + 2 * q + r + 2 by ring,
      show i + p + q + (i + p + q + r) - 2 * i + 1 = 2 * p + 2 * q + r + 1 by ring,
      show i + p + q + (i + p + q + r) - i + 1 = i + 2 * p + 2 * q + r + 1 by ring,
      show i + p + q - i + 1 = p + q + 1 by ring,
      show i + p + q + r - i + 1 = p + q + r + 1 by ring,
      show i + p + q + (i + p + q + r) - 2 * (i + p) + 2 = 2 * q + r + 2 by ring,
      show i + p + q + (i + p + q + r) - 2 * (i + p) + 1 = 2 * q + r + 1 by ring,
      show i + p + q + (i + p + q + r) - (i + p) + 1 = i + p + 2 * q + r + 1 by ring,
      show i + p + q - (i + p) + 1 = q + 1 by ring,
      show i + p + q + r - (i + p) + 1 = q + r + 1 by ring]
    have h1 : i + p + q ≠ 0 := ha.ne'
    have h2 : i + p + q + r ≠ 0 := hb.ne'
    have h3 : p + q + r + 1 ≠ 0 := by positivity
    have h4 : q + 1 ≠ 0 := by positivity
    have h5 : q + r + 1 ≠ 0 := by positivity
    have h6 : p + q + 1 ≠ 0 := by positivity
    have h7 : p + 2 * q + r + 2 ≠ 0 := by positivity
    have h8 : i + 2 * p + 2 * q + r + 1 ≠ 0 := by positivity
    have h9 : i + p + 2 * q + r + 1 ≠ 0 := by positivity
    -- common denominator, one term at a time
    obtain ⟨D, hD⟩ : ∃ D, D = (i + p + q) * (q + r + 1) * (i + p + q + r) * (p + q + r + 1)
      * (p + 2 * q + r + 2) * (i + p + 2 * q + r + 1) * (i + 2 * p + 2 * q + r + 1)
      * ((q + 1) * (p + q + 1)) := ⟨_, rfl⟩
    have hD0 : D ≠ 0 := by rw [hD]; positivity
    have t0 : (2 : ℝ) = 2 * D / D := by field_simp
    have t1 : (i + p + q + r + 1) * (p + q) / ((i + p + q) * (p + q + r + 1))
            * ((i + p + q + 1) * (q + r) / ((i + p + q + r) * (q + 1)))
        = (i + p + q + r + 1) * (p + q) * (i + p + q + 1) * (q + r) * ((q + r + 1)
          * (p + 2 * q + r + 2) * (i + p + 2 * q + r + 1) * (i + 2 * p + 2 * q + r + 1)
          * (p + q + 1)) / D := by
      rw [hD, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]; ac_rfl
    have t2 : (i + p + q + r + 1) * q / ((i + p + q) * (q + r + 1))
            * ((i + p + q + 1) * (p + q + r) / ((i + p + q + r) * (p + q + 1)))
        = (i + p + q + r + 1) * q * (i + p + q + 1) * (p + q + r) * ((p + q + r + 1)
          * (p + 2 * q + r + 2) * (i + p + 2 * q + r + 1) * (i + 2 * p + 2 * q + r + 1)
          * (q + 1)) / D := by
      rw [hD, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]; ac_rfl
    have t3 : (i + p + q + r + 1) / (i + p + q) * ((p + 1) * (i * (2 * p + 2 * q + r + 2)
          * (2 * p + 2 * q + r + 1) / ((i + 2 * p + 2 * q + r + 1) * (p + q + 1)
          * (p + q + r + 1))) / (p + 2 * q + r + 2))
        = (i + p + q + r + 1) * (p + 1) * i * (2 * p + 2 * q + r + 2) * (2 * p + 2 * q + r + 1)
          * ((q + r + 1) * (i + p + q + r) * (i + p + 2 * q + r + 1) * (q + 1)) / D := by
      rw [hD, ← mul_div_assoc (p + 1), div_div, div_mul_div_comm,
        div_eq_div_iff (by positivity) (by positivity)]; ac_rfl
    have t4 : (i + p + q + r + 1) / (i + p + q) * ((1 - p) * ((i + p) * (2 * q + r + 2)
          * (2 * q + r + 1) / ((i + p + 2 * q + r + 1) * (q + 1)
          * (q + r + 1))) / (p + 2 * q + r + 2))
        = (i + p + q + r + 1) * (1 - p) * (i + p) * (2 * q + r + 2) * (2 * q + r + 1)
          * ((p + q + r + 1) * (i + p + q + r) * (i + 2 * p + 2 * q + r + 1) * (p + q + 1))
          / D := by
      rw [hD, ← mul_div_assoc (1 - p), div_div, div_mul_div_comm,
        div_eq_div_iff (by positivity) (by positivity)]; ac_rfl
    rw [mul_add ((i + p + q + r + 1) / (i + p + q)), t1, t2, t3, t4]
    nth_rewrite 1 [t0]
    rw [← mul_div_mul_right _ ((i + p + q) * (q + r + 1) * (i + p + q + r) * (p + q + r + 1)
      * (p + 2 * q + r + 2) * (i + p + 2 * q + r + 1) * (i + 2 * p + 2 * q + r + 1))
      (mul_ne_zero h4 h6), ← hD, ← add_div, ← sub_div, ← sub_div, ← sub_div]
    congr 1
    rw [hD]
    unfold slackPoly
    ring

/-- The rational inequality behind `point`, for `i ≤ j ≤ a ≤ b` with `j = i + p`, `a = j + q`,
`b = a + r`. -/
theorem rational_ineq (i p q r : ℝ) (hi : 0 ≤ i) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (ha : 0 < i + p + q) :
    (i + p + q + r + 1) / (i + p + q)
      * ((p + 1) * ef (i + p + q) (i + p + q + r) i / (p + 2 * q + r + 2)
        + (1 - p) * ef (i + p + q) (i + p + q + r) (i + p) / (p + 2 * q + r + 2))
      ≤ 2 - (i + p + q + r + 1) * (p + q) / ((i + p + q) * (p + q + r + 1))
            * ((i + p + q + 1) * (q + r) / ((i + p + q + r) * (q + 1)))
          - (i + p + q + r + 1) * q / ((i + p + q) * (q + r + 1))
            * ((i + p + q + 1) * (p + q + r) / ((i + p + q + r) * (p + q + 1))) := by
  rw [← sub_nonneg, point_identity i p q r hi hp hq hr ha]
  have := slackPoly_nonneg hi hp hq hr
  positivity

end GammaULC
