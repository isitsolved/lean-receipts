import QiJets

/-! Two elementary inequalities used for the logarithmic derivative obstruction. -/
noncomputable section
namespace QiGeneral
set_option maxHeartbeats 1600000

theorem second_lower {t p h₁ h₂ : ℝ} (hp : 2 ≤ p) (ht : 0 < t)
    (h₁p : 0 < h₁) (h₂p : 0 < h₂)
    (htp : 36*p^2 ≤ t) (hl : t ≤ p*h₁)
    (hu : p*h₁ ≤ (t+(p-1))) (hl' : t*h₁ ≤ (p+1)*h₂) :
    t^2 ≤ 8*p^2*(h₂-h₁^2/2) := by
  have he : p*h₁ ≤ (13/12) * t := by nlinarith
  have he' : (4/3)*(p+1)*h₂ ≤ 2*p*h₂ := by
    exact mul_le_mul_of_nonneg_right (by linarith) h₂p.le
  have hi : t*h₁ ≤ 8*p*(h₂-h₁^2/2) := by
    linear_combination 4*he' + 4*h₁*he + 16/3*hl'
  have hp' : 0 < p := by linarith
  linear_combination t*hl + p*hi

theorem obstruction {t p u v w c : ℝ}
    (hp : 2 ≤ p) (ht : 0 < t) (htp : 36*p^2 ≤ t)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hc : t^2 ≤ 8*p^2*c)
    (h₁ : (p+16*p^2)*v ≤ (t+(p-1)+16*p^2)*u)
    (h₂ : (p+16*p^2+1)*w ≤ (t+(p-1)+16*p^2+1)*v)
    (hlog : 2*c*u ≤ (16*p^2+2)*w) : False := by
  have hi : t+(p-1)+16*p^2+1 ≤ (3/2)*t := by nlinarith
  have hv' : 16*p^2*v ≤ (3/2)*t*u := by
    have hh := mul_le_mul_of_nonneg_right
      (show t+(p-1)+16*p^2 ≤ (3/2)*t by linarith) hu.le
    nlinarith
  have hw' : (16*p^2+2)*w ≤ (3/2)*t*v := by
    have hh := mul_le_mul_of_nonneg_right hi hv.le
    nlinarith
  have h : 4*t^2*u ≤ (9/4)*t^2*u := by
    linear_combination 4*u*hc + 16*p^2*hlog + 16*p^2*hw' + 3/2*t*hv'
  nlinarith [show 0 < t^2*u by positivity]

end QiGeneral

