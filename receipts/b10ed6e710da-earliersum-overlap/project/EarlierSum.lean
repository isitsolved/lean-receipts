import Mathlib.Data.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Letac.EarlierSum

theorem overlap (P F R : ℤ) (hp : P = 0) (hf : F = 0)
    (hr : 0 ≤ R) (he : R = P+F-1) : False := by omega

theorem pairOrder (m m₁ r r₁ i s z t n : ℤ) (hn : n = 2 ∨ n = 3) (hi : 0 ≤ i) (hs : 0 ≤ s)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (h : i+s+z = 1+n*(m₁-m))
    (h' : i+t = 1+n*(r₁-r)) : m ≤ m₁ ∧ r ≤ r₁ := by
  rcases hn with h2 | h3
  · subst n; omega
  · subst n; omega

theorem endpoint (b B M l g : ℝ) (hb : 0 < b) (hb' : b < 1/10)
    (hl : -1 ≤ l ∧ l ≤ 1) (hg : -1 ≤ g ∧ g ≤ 1)
    (he : B = b*((2-b)*l+g-M)) (hp : 0 < B) :
    10*B < 3-M := by
  have hu : (2-b)*l+g ≤ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hl.2 (show 0 ≤ 2-b by linarith)]
  have h : B ≤ b*(3-M) := by
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith) hb.le
  have hpos : 0 < 3-M := by
    by_contra! hle
    linarith [mul_nonpos_of_nonneg_of_nonpos hb.le hle]
  nlinarith

theorem eliminate (V C t d A l x M j y G : ℝ)
    (h : V*j = C-M) (hm : 3*M = (5-t)*l-V*y-4*x-d*A)
    (hc : 3*d*j-(1+t)*l+2*x+G*y+d*(2*A-3) = 0) :
    d*(3*C-(5-t)*l+4*x+d*A)+V*(-(1+t)*l+2*x+d*(2*A-3)+(G+d)*y)=0 := by
  linear_combination V*hc-3*d*h+d*hm

theorem divisor (a b c d V x : ℤ)
    (he : 8*(2*d+V)*x+a*d^2+b*d+c = 0) :
    (2*d+V) ∣ V^2*a-2*V*b+4*c := by
  use a*(V-2*d)-2*b-32*x
  linear_combination 4*he

theorem quadraticTail (a b c n : ℝ) (ha : a < 0) (hb : a+b+c ≤ a)
    (hc : a+2*b+4*c-(a+b+c) ≤ a+b+c-a) (hn : 1 ≤ n) :
    a+b*n+c*n^2 < 0 := by
  have hh : c ≤ 0 := by linarith
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (show b+c ≤ 0 by linarith)
    (show 0 ≤ n by linarith), mul_nonpos_of_nonpos_of_nonneg hh
    (show 0 ≤ n^2-n by nlinarith)]

theorem largeH (b H u v w : ℝ) (hb : 0 < b) (hb' : b < 1/10)
    (hu : 0 < u) (hv : v = 1-(1-b)*b-u)
    (hw : w = v-(1-b)*b-H*b) (ineq : (1+b)*u+(1-b)*w < 2*b*v) :
    6 < H := by
  by_contra! hh
  rw [hw,hv] at ineq
  have h1 := mul_le_mul_of_nonneg_right hh (show 0 ≤ b*(1-b) by nlinarith)
  have h2 : 0 < 1-11*b+12*b^2-4*b^3 := by
    nlinarith [mul_pos (show 0 < b^2 by nlinarith) (show 0 < 1/10-b by linarith), sq_nonneg (b-1/10)]
  nlinarith

theorem traceOrder (k z D E G : ℝ) (hk : 0 ≤ k)
    (hd : D ≤ 0) (he : 0 < E) (hg : 0 ≤ G)
    (eq : E+(z-1)*G+(k-2*z+2)*D = 0) : 2*z ≤ k+2 := by
  by_contra! hn
  nlinarith [mul_nonneg (show 0 ≤ z-1 by linarith) hg,
    mul_nonneg_of_nonpos_of_nonpos (show k-2*z+2 ≤ 0 by linarith) hd]

theorem secondary (H k h : ℝ) (hh : 7 ≤ H) (hk : 0 ≤ k) (hr : 0 ≤ h)
    (he : 2*H^2+H*(-3+3*k+h)+4*k^2-9*k-5*h-22 ≤ 0) : False := by
  nlinarith [mul_le_mul_of_nonneg_right hh hk, mul_le_mul_of_nonneg_right hh hr]

theorem boundedCounts (m h k : ℤ) (hm : 0 ≤ m) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hb : 5*(k+m*h)<35+3*m) (hc : h ≥ 1 ∨ m < k) :
    m ≤ 17 ∧ k ≤ 17 ∧ (m = 0 ∨ h ≤ 17) := by
  have h0 := mul_nonneg hm hh
  have h1 : m ≤ 17 := by
    rcases hc with h | h
    · have h2 := mul_le_mul_of_nonneg_left h hm
      omega
    · omega
  by_cases hz : m = 0
  · omega
  have h2 := mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) hh
  omega

theorem nonnegative (m k W M : ℝ) (hk : 1 ≤ k) (hm : k < m)
    (hw : 3*m ≤ W) (he : -(k+6)*m-2 ≤ W*M)
    (hb : M < 3-5*(1+k)) : False := by
  nlinarith [mul_le_mul_of_nonpos_right hw (show M ≤ 0 by linarith),
    mul_lt_mul_of_pos_left hb (show 0 < m by linarith),
    mul_le_mul_of_nonneg_right hk (show 0 ≤ m by linarith)]

theorem negativeBound (m k z W M : ℝ) (hk : 1 ≤ k) (hm : k+1 ≤ m)
    (hz : 0 ≤ z) (hw : 3*m+2 ≤ W) (hd : 4*(m-k) ≤ W)
    (he : W*(-M) ≤ 2*(m-k)*z+8*m+k+6) : -M ≤ z/2+3 := by
  by_contra! hb
  nlinarith [mul_lt_mul_of_pos_left hb (show 0 < W by linarith),
    mul_le_mul_of_nonneg_right hd hz]

theorem largeZ (k z M : ℤ) (he : 10*(k+1)+1 < -2*M)
    (hb : -2*M ≤ z+6) : 10*k+6 ≤ z := by omega

theorem lowerP (m k z p : ℝ) (hk : 1 ≤ k) (hm : 10*k+6 ≤ m)
    (he : 2*(m-k)*(z-p) ≤ m*(k+8)) : z-k-9/2 ≤ p := by
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_left h (show 0 < m-k by linarith),
    mul_le_mul_of_nonneg_right hm (show 0 ≤ k by linarith)]

theorem roundP (k z p : ℤ) (hp : 2*z-2*k-9 ≤ 2*p) :
    z-k-4 ≤ p := by omega

theorem negative (k z p : ℝ) (hk : 1 ≤ k) (hz : 10*k+6 ≤ z)
    (hp : z-k-4 ≤ p) (hu : (1+k)*p < z+5) : False := by
  nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+k by linarith),
    mul_le_mul_of_nonneg_left hz (show 0 ≤ k by linarith)]

end Letac.EarlierSum

#print axioms Letac.EarlierSum.overlap
#print axioms Letac.EarlierSum.pairOrder
#print axioms Letac.EarlierSum.endpoint
#print axioms Letac.EarlierSum.eliminate
#print axioms Letac.EarlierSum.divisor
#print axioms Letac.EarlierSum.quadraticTail
#print axioms Letac.EarlierSum.largeH
#print axioms Letac.EarlierSum.traceOrder
#print axioms Letac.EarlierSum.secondary
#print axioms Letac.EarlierSum.boundedCounts
#print axioms Letac.EarlierSum.nonnegative
#print axioms Letac.EarlierSum.negativeBound
#print axioms Letac.EarlierSum.largeZ
#print axioms Letac.EarlierSum.lowerP
#print axioms Letac.EarlierSum.roundP
#print axioms Letac.EarlierSum.negative
