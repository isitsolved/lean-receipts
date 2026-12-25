import Mathlib.Data.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Letac.TriplePair

theorem overlap (f g r : ℤ) (hf : f = 0) (hg : g ≤ 1) (hr : 0 ≤ r)
    (h : r = f+g-2) : False := by omega

theorem negDigit (q j s w : ℤ) (hq : q = 0) (hj : 0 ≤ j) (hs : 0 ≤ s)
    (hw : 0 ≤ w) (h : s+2*w = 2*q-j+1-2) : False := by omega

theorem posDigit (u t v z : ℤ) (hu : 0 ≤ u) (ht : u ≤ t)
    (hv : 0 ≤ v) (hz : 0 ≤ z) (hh : v+z ≤ 1)
    (h : v+2*z = 2*t-u+2) : u = 0 ∧ t = 0 ∧ v = 0 ∧ z = 1 := by omega

theorem triple (d d' w k : ℤ) (hd : d = 0) (hd' : d' = 0)
    (hw : w = 2-d+1) (hk : k = d+d') : w = 3 ∧ k = 0 := by omega

theorem order (m a b : ℤ) (hm : 0 ≤ m) (h : m = 1+3*(b-a)) :
    a ≤ b := by omega

theorem mass (b u : ℝ) :
    let a := 1-b
    let v := 1-a*b-u
    a*v+b*u+u = 1+b^3-2*b*v := by dsimp; ring

theorem countBound (i j r R s S D p T q : ℤ)
    (hi : 0 ≤ i) (hj : j ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hR : 0 ≤ R) (hR' : R ≤ 1) (hs : 0 ≤ s) (hS : 0 ≤ S) (hp : 0 ≤ p)
    (ht : 1 ≤ T) (hq : q ≤ 1) (ho : i+r ≤ j+R+D)
    (h : 2*q = 2*p+4*T-6+s+S+R-3*r+4*D) :
    -2 ≤ D ∧ D ≤ 1 ∧ 2*p+s+S ≤ 11 := by omega

theorem endDifference (a T l M N : ℝ)
    (h : a^4-T*a^3+(l+T-1)*a^2-M*a+N = 0) :
    l-M+N = (1-a)*((1+a)*l+a^2*(a+1-T)-M) := by
  linear_combination h

theorem lowerK (H d T P p j k D : ℝ) (hh : 7 ≤ H) (hd : 1 ≤ d)
    (ht : 1 ≤ T) (hP : -1 ≤ P) (hp : 0 ≤ p) (hj : j ≤ 1) (hk : 0 ≤ k)
    (hD : 0 ≤ D) :
    4*(H+d-1)-2*D ≤ (H+d+2*T-3+P+1)*(H+P-2)+2+2*d*p-2*(j-k)+2*P*D := by
  nlinarith [mul_nonneg (show 0 ≤ H+d+2*T-3+P+1 by linarith)
    (show 0 ≤ H+P-2-4 by linarith), mul_nonneg (show 0 ≤ P+1 by linarith) hD]

theorem largeDelta (H d D B l b : ℝ) (hh : 7 ≤ H) (hd : 1 ≤ d)
    (hD : 0 ≤ D) (hl : 0 ≤ l) (hb : 0 < b) (hb' : b ≤ 1/10)
    (hk : 4*(H+d-1)-2*D ≤ 8*B-4*l)
    (he : 3*B ≤ b*(5+2*d-(H-2)*D)) : 2*(H+d-1) < D := by
  have h1 : 3*B ≤ 1/10*(5+2*d) := by
    calc
      _ ≤ b*(5+2*d-(H-2)*D) := he
      _ ≤ b*(5+2*d) := mul_le_mul_of_nonneg_left (by nlinarith) hb.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hb' (by linarith)
  have h2 : 3*(H+d-1) < 2*D := by linarith
  have h3 : 5+2*d-(H-2)*D < 0 := by nlinarith
  linarith [mul_neg_of_pos_of_neg hb h3]

theorem largeZ (r d D z : ℝ) (hr : 2*d+2 ≤ r) (hd : 1 ≤ d)
    (hD : 0 ≤ D) (h : (r-2)*D ≤ 2*d*z) : D ≤ z := by
  nlinarith [mul_le_mul_of_nonneg_right hr hD]

theorem nonnegative (r z D l V T : ℝ) (hr : r ≤ 3*D-1) (hD : 15 ≤ D)
    (hl : 0 ≤ l) (hv : 14 ≤ V) (ht : 1 ≤ T) (hz : D ≤ z)
    (h : 3*z*(4*l+V-4) ≤ (4*r+4-2*T)*l+V*D/2+33) : False := by
  nlinarith [mul_le_mul_of_nonneg_right hz (show 0 ≤ 4*l+V-4 by linarith),
    mul_le_mul_of_nonneg_right hr hl,
    mul_le_mul_of_nonneg_right hv (show 0 ≤ D by linarith)]

theorem shift (L A l d H p p' T M : ℝ) :
    let L' := L+2*d*(A-l)+l*(p'-H-p+2-2*T)+2*M
    L'-2*l-L = 2*d*A-(H+p-p'+2*d+2*T)*l+2*M := by dsimp; ring

theorem errorBound (A T L s a E : ℤ) (hA : 1 ≤ A ∧ A ≤ 2)
    (hT : 1 ≤ T ∧ T ≤ 2) (hL : 1 ≤ L ∧ L ≤ 5)
    (hs : -1 ≤ s ∧ s ≤ 1) (ha : a = 0 ∨ a = 4-T)
    (he : E = a+s-L ∨ E = -A+s) :
    -6 ≤ E ∧ E ≤ 3 ∧ (a = 0 → E ≤ 0) := by omega

theorem positiveB (Q d T n b A E g B : ℝ) (hQ : 6 ≤ Q) (hd : 1 ≤ d)
    (ht : 1 ≤ T) (hn : 1 ≤ n) (hb : 0 < b) (ha : 1 ≤ A)
    (he : E ≤ 3) (hg : -1 ≤ g)
    (h : 2*B = b*((Q+2*d+2*T-4+2*b)*n+2*d*A-E+2*g)) : 0 < B := by
  have h1 : 0 < (Q+2*d+2*T-4+2*b)*n+2*d*A-E+2*g := by
    nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ Q+2*d+2*T-4+2*b by linarith)]
  linarith [mul_pos hb h1]

theorem growth (D d Q n V C : ℝ) (hD : 0 ≤ D) (hd : 1 ≤ d)
    (hq : 6 ≤ Q) (hn : 1 ≤ n) (hv : 10 ≤ V) (hc : -9 ≤ C)
    (hc' : 0 < D → 0 ≤ C)
    (h : (4*D-4*d-Q-4)*n = V*D+C) : 4*d+Q+4 < 4*D := by
  rcases hD.eq_or_lt with hh | hh
  · subst D
    nlinarith [mul_le_mul_of_nonneg_right (show 4*d+Q+4 ≥ 14 by linarith)
      (show 0 ≤ n by linarith)]
  · by_contra! hle
    nlinarith [hc' hh, mul_nonpos_of_nonpos_of_nonneg
      (show 4*D-4*d-Q-4 ≤ 0 by linarith) (show 0 ≤ n by linarith)]

theorem factor (r d Q n A : ℝ) :
    (r-1)*((4*d+Q+4)*n+4*d*A-4)-d*((2*r+2+Q+2*d)*n+2*A*(r+1+d)+8) =
    (r-1-d)*(2*d+Q+4)*n+2*d*A*(r-3-d)-4*(r-1)-8*d := by ring

theorem negative (r d Q n A D z W : ℝ) (hr : 3*d+11 ≤ r) (hd : 1 ≤ d)
    (hq : 6 ≤ Q) (hn : 1 ≤ n) (ha : 1 ≤ A) (hD : 0 < D)
    (hb : 0 < 2*d*z-(r-1)*(1+D))
    (h1 : (4*d+Q+4)*n+4*d*A-4 ≤ D*W)
    (h2 : 2*z*W ≤ (2*r+2+Q+2*d)*n+2*A*(r+1+d)+8) : False := by
  have hu : 12 ≤ (2*d+Q+4)*n := by
    nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*d+Q+4 by linarith)]
  have hw : 0 < W := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hD.le h,
      mul_le_mul_of_nonneg_left hn (show 0 ≤ 4*d+Q+4 by linarith)]
  have he : 0 < (r-1-d)*(2*d+Q+4)*n+2*d*A*(r-3-d)-4*(r-1)-8*d := by
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ r-1-d by linarith),
      mul_nonneg (show 0 ≤ 2*d*A by nlinarith) (show 0 ≤ r-3-d by linarith)]
  rw [← factor] at he
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ r-1 by linarith)
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ d by linarith)
  have h5 := mul_pos (show 0 < 2*d*z-(r-1)*D by linarith) hw
  linarith only [he,h3,h4,h5]

end Letac.TriplePair

#print axioms Letac.TriplePair.overlap
#print axioms Letac.TriplePair.negDigit
#print axioms Letac.TriplePair.posDigit
#print axioms Letac.TriplePair.triple
#print axioms Letac.TriplePair.order
#print axioms Letac.TriplePair.mass
#print axioms Letac.TriplePair.countBound
#print axioms Letac.TriplePair.endDifference
#print axioms Letac.TriplePair.lowerK
#print axioms Letac.TriplePair.largeDelta
#print axioms Letac.TriplePair.largeZ
#print axioms Letac.TriplePair.nonnegative
#print axioms Letac.TriplePair.shift
#print axioms Letac.TriplePair.errorBound
#print axioms Letac.TriplePair.positiveB
#print axioms Letac.TriplePair.growth
#print axioms Letac.TriplePair.factor
#print axioms Letac.TriplePair.negative
