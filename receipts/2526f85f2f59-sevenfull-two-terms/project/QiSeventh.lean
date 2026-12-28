import QiPolynomial
import QiCurvature

/-! The seventh conjecture on logarithmic concavity. -/
open Set Real MeasureTheory
noncomputable section
namespace QiArc
set_option maxHeartbeats 4300000

def term (n : ℕ) (c t : ℝ) := c * t^(2*n)
def major (n : ℕ) (r t : ℝ) :=
  term n (1+r*(1+2*r)) t + term (n+1) (r*(-11*r/2-1)) t +
  term (n+2) (11*r^2/2) t + term (n+3) (-5*r^2/2) t + term (n+4) (r^2/2) t

theorem iterm (n : ℕ) (c : ℝ) : IntervalIntegrable (term n c) volume 0 1 :=
  (show Continuous (term n c) by unfold term; fun_prop).intervalIntegrable _ _

theorem intterm (n : ℕ) (c : ℝ) :
    (∫ t in (0:ℝ)..1, term n c t) = c / (2*(n:ℝ)+1) := by
  unfold term
  rw [intervalIntegral.integral_const_mul, imonomial]
  ring

theorem major_eq (n : ℕ) (r : ℝ) :
    (2*(n:ℝ)+1)*(∫ t in (0:ℝ)..1, major n r t) - 1 =
      2*r*V (2*(n:ℝ)+1) r/Q (2*(n:ℝ)+1) := by
  unfold major
  have h₀ := iterm n (1+r*(1+2*r))
  have h₁ := iterm (n+1) (r*(-11*r/2-1))
  have h₂ := iterm (n+2) (11*r^2/2)
  have h₃ := iterm (n+3) (-5*r^2/2)
  have h₄ := iterm (n+4) (r^2/2)
  rw [intervalIntegral.integral_add (((h₀.add h₁).add h₂).add h₃) h₄,
      intervalIntegral.integral_add ((h₀.add h₁).add h₂) h₃,
      intervalIntegral.integral_add (h₀.add h₁) h₂, intervalIntegral.integral_add h₀ h₁]
  simp only [intterm]
  push_cast
  unfold Q V
  rw [show 2*((n:ℝ)+1)+1=2*n+1+2 by ring, show 2*((n:ℝ)+2)+1=2*n+1+4 by ring,
      show 2*((n:ℝ)+3)+1=2*n+1+6 by ring, show 2*((n:ℝ)+4)+1=2*n+1+8 by ring]
  field_simp
  ring

theorem upper (n : ℕ) {x : ℝ} (hx : x^2 ≤ 1) :
    U n x ≤ 2*b x*V (2*(n:ℝ)+1) (b x)/Q (2*(n:ℝ)+1) := by
  have h : (1+x^2)*M n x ≤ ∫ t in (0:ℝ)..1, major n (b x) t := by
    unfold M
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one ((iw n x).const_mul _)
      ((show Continuous (major n (b x)) by unfold major term; fun_prop).intervalIntegrable _ _)
    intro t ht
    have ht' : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
    have hr := mul_le_mul_of_nonneg_left (rational_bound hx ht') (pow_nonneg ht.1 (2*n))
    unfold major term b w
    simp only [Nat.mul_add, pow_add]
    convert hr using 1 <;> ring
  rw [← major_eq]
  unfold U A
  linear_combination (2*(n:ℝ)+1)*h

theorem seventh_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    deriv (deriv (L n)) x < 0 := by
  have hs : x^2 ≤ 1 := by nlinarith
  have hb : 0 < b x := by unfold b; positivity
  have hb' : b x ≤ 1/2 := by
    unfold b
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hu := unonneg n x
  rw [lder2 n hx]
  apply mul_neg_of_neg_of_pos _ (curvature_bound (by positivity) hb hb' hu (upper n hs))
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

theorem seventh_conjecture (n : ℕ) :
    StrictConcaveOn ℝ (Ioo (0:ℝ) 1) (fun x => log (A n x)) := by
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioo _ _)
  · exact fun _ hx => (lder n hx.1).continuousAt.continuousWithinAt
  · exact fun _ hx => seventh_deriv n hx.1 hx.2.le

end QiArc
#print axioms QiArc.seventh_deriv
#print axioms QiArc.seventh_conjecture

