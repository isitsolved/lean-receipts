import QiCertificate

open Set Real MeasureTheory
open scoped Interval
noncomputable section
namespace QiReal
set_option maxHeartbeats 5000000
variable {m : ℝ}

def cubic (r c z : ℝ) := 1+r*(1-z)+r^2*(1-z)^2+r^3*(1-z)^3+c*(1-z)^4

def cpoly (m r c t : ℝ) :=
  term m 0 (1+r+r^2+r^3+c) t + term m 1 (-r-2*r^2-3*r^3-4*c) t +
  term m 2 (r^2+3*r^3+6*c) t + term m 3 (-r^3-4*c) t + term m 4 c t

theorem cpoly_eq (m r c t : ℝ) : cpoly m r c t = cubic r c (T m t) := by
  unfold cpoly cubic term
  ring

theorem cpoly_int (hm : 0 < m) (r c : ℝ) :
    (∫ t in (0:ℝ)..1, cpoly m r c t) - 1 = poly m (2*r-1) + 2*c*tail m := by
  unfold cpoly
  have h₀ := iterm hm 0 (1+r+r^2+r^3+c)
  have h₁ := iterm hm 1 (-r-2*r^2-3*r^3-4*c)
  have h₂ := iterm hm 2 (r^2+3*r^3+6*c)
  have h₃ := iterm hm 3 (-r^3-4*c)
  have h₄ := iterm hm 4 c
  rw [intervalIntegral.integral_add (((h₀.add h₁).add h₂).add h₃) h₄,
      intervalIntegral.integral_add ((h₀.add h₁).add h₂) h₃,
      intervalIntegral.integral_add (h₀.add h₁) h₂, intervalIntegral.integral_add h₀ h₁]
  norm_num [intterm hm]
  unfold poly tail
  field_simp
  ring

theorem cubic_bounds {x z : ℝ} (hz : 0 ≤ z) (hx : b x ≤ 5/8) :
    cubic (b x) 0 z ≤ (1+x^2)*(1/(1+x^2*z)) ∧
      (1+x^2)*(1/(1+x^2*z)) ≤ cubic (b x) (1/2) z := by
  have hb : 0 ≤ b x := by unfold b; positivity
  have hr : b x*(1-z) ≤ 5/8 := by nlinarith
  have hh : 0 < 1-b x*(1-z) := by linarith
  have he : (1+x^2)*(1/(1+x^2*z)) = 1/(1-b x*(1-z)) := by
    rw [mul_one_div, div_eq_div_iff (by positivity) hh.ne']
    unfold b
    field_simp
    ring
  rw [he, le_div_iff₀ hh, div_le_iff₀ hh]
  have hu := pow_le_pow_left₀ hb hx 4
  unfold cubic
  constructor
  · have h : 0 ≤ (b x*(1-z))^4 := by positivity
    linear_combination h
  · have h := mul_le_mul_of_nonneg_right
      (show b x^4 ≤ 1/2*(1-b x*(1-z)) by linarith) (show 0 ≤ (1-z)^4 by positivity)
    linear_combination h

theorem polynomial_sandwich (hm : 0 < m) {x : ℝ} (hx : δ x ≤ 1/4) :
    poly m (δ x) ≤ U m x ∧ U m x ≤ poly m (δ x) + tail m := by
  have hb : b x ≤ 5/8 := by unfold δ at hx; linarith
  have hc := cT hm
  have hi (c : ℝ) : IntervalIntegrable (cpoly m (b x) c) volume 0 1 :=
    (show Continuous (cpoly m (b x) c) by unfold cpoly term; fun_prop).intervalIntegrable _ _
  have hw := ((cw hm x).intervalIntegrable (μ := volume) 0 1).const_mul (1+x^2)
  have hlo := cpoly_int hm (b x) 0
  have hhi := cpoly_int hm (b x) (1/2)
  norm_num at hlo hhi
  unfold U A δ
  rw [← intervalIntegral.integral_const_mul]
  constructor
  · rw [← hlo]
    apply sub_le_sub_right
    apply intervalIntegral.integral_mono_on zero_le_one (hi 0) hw
    intro t _
    rw [cpoly_eq]
    exact (cubic_bounds (tnonneg _ _) hb).1
  · rw [← hhi]
    apply sub_le_sub_right
    apply intervalIntegral.integral_mono_on zero_le_one hw (hi (1/2))
    intro t _
    rw [cpoly_eq]
    exact (cubic_bounds (tnonneg _ _) hb).2

end QiReal

