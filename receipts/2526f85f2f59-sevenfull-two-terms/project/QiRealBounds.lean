import QiReal

open Set Real Filter MeasureTheory
open scoped Topology Interval
noncomputable section
namespace QiReal
open QiArc (Q V)
set_option maxHeartbeats 3900000
variable {m : ℝ}

def term (m : ℝ) (j : ℕ) (c t : ℝ) := c*T m t^j
def major (m r t : ℝ) :=
  term m 0 (1+r*(1+2*r)) t + term m 1 (r*(-11*r/2-1)) t +
  term m 2 (11*r^2/2) t + term m 3 (-5*r^2/2) t + term m 4 (r^2/2) t

theorem iterm (hm : 0 < m) (j : ℕ) (c : ℝ) :
    IntervalIntegrable (term m j c) volume 0 1 :=
  (continuous_const.mul ((cT hm).pow j)).intervalIntegrable _ _

theorem intterm (hm : 0 < m) (j : ℕ) (c : ℝ) :
    (∫ t in (0:ℝ)..1, term m j c t) = c*m / (m+2*j) := by
  unfold term
  rw [intervalIntegral.integral_const_mul]
  have he : (∫ t in (0:ℝ)..1, T m t^j) = ∫ t in (0:ℝ)..1, t^((2/m)*(j:ℝ)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [T, abs_of_nonneg ht.1, Real.rpow_mul_natCast ht.1]
  have hp : 0 ≤ (2/m)*(j:ℝ) := by positivity
  rw [he, integral_rpow (Or.inl (by linarith : -1 < (2/m)*(j:ℝ))),
      Real.one_rpow, Real.zero_rpow (by positivity)]
  field_simp
  ring

theorem major_eq (hm : 0 < m) (r : ℝ) :
    (∫ t in (0:ℝ)..1, major m r t) - 1 = 2*r*V m r/Q m := by
  unfold major
  have h₀ := iterm hm 0 (1+r*(1+2*r))
  have h₁ := iterm hm 1 (r*(-11*r/2-1))
  have h₂ := iterm hm 2 (11*r^2/2)
  have h₃ := iterm hm 3 (-5*r^2/2)
  have h₄ := iterm hm 4 (r^2/2)
  rw [intervalIntegral.integral_add (((h₀.add h₁).add h₂).add h₃) h₄,
      intervalIntegral.integral_add ((h₀.add h₁).add h₂) h₃,
      intervalIntegral.integral_add (h₀.add h₁) h₂, intervalIntegral.integral_add h₀ h₁]
  norm_num [intterm hm]
  unfold Q V
  field_simp
  ring

theorem upper (hm : 0 < m) {x : ℝ} (hx : x^2 ≤ 1) :
    U m x ≤ 2*b x*V m (b x)/Q m := by
  rw [← major_eq hm, U, A, ← intervalIntegral.integral_const_mul]
  have ht := cT hm
  apply sub_le_sub_right
  apply intervalIntegral.integral_mono_on zero_le_one
    (((cw hm x).intervalIntegrable _ _).const_mul _)
    ((show Continuous (major m (b x)) by unfold major term; fun_prop).intervalIntegrable _ _)
  intro t h
  have hd := tnonneg m t
  have hs := Real.sq_sqrt hd
  have hr := QiArc.rational_bound hx (show (√(T m t))^2 ≤ 1 by rw [hs]; exact tle hm h)
  rw [show (√(T m t))^4=(T m t)^2 by rw [show 4=2*2 by decide, pow_mul, hs],
      show (√(T m t))^6=(T m t)^3 by rw [show 6=2*3 by decide, pow_mul, hs],
      show (√(T m t))^8=(T m t)^4 by rw [show 8=2*4 by decide, pow_mul, hs], hs] at hr
  unfold w major term b
  convert hr using 1 <;> ring

theorem curvature_neg (hm : 0 < m) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    deriv (deriv (L m)) x < 0 := by
  have hs : x^2 ≤ 1 := by nlinarith
  have hb : 0 < b x := by unfold b; positivity
  have hb' : b x ≤ 1/2 := by
    unfold b
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hu := upos hm hx
  rw [lder2 hm hx]
  apply mul_neg_of_neg_of_pos _ (QiArc.curvature_bound hm hb hb' hu.le (upper hm hs))
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hm) (by positivity)

end QiReal

