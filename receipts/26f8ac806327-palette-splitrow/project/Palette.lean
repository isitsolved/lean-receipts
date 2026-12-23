import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace Letac.Palette
set_option maxHeartbeats 1300000

-- A simultaneous split x+y=w, with a possible fourth partner z-k*x.
theorem splitRow (a w z x k m n t r : ℝ)
    (row : (1-a)*x + a*(w-x) + m*x + n*(w-x) + t*(z-k*x) = r) :
    (1+m-n-t*k-2*a)*x = r-a*w-n*w-t*z := by
  linarith only [row]

-- Reverse the choice of the unknown when w-x is smaller.
theorem otherSplit (a w z x k m n t r : ℝ)
    (row : (1-a)*(w-x) + a*x + m*x + n*(w-x) + t*(z-k*x) = r) :
    (1+m-n-t*k-2*(1-a))*x = r-(1-a)*w-n*w-t*z := by
  linarith only [row]

theorem mass (M x r n w t z eps : ℝ)
    (hx : |x| ≤ 1) (hr : |r| ≤ 1) (hn : 0 ≤ n) (ht : 0 ≤ t)
    (hw : eps ≤ w) (hz : eps ≤ z)
    (eq : M*x = r-n*w-t*z) :
    eps*(n+t) ≤ 1+|M| := by
  have h : |M*x| ≤ |M| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  linarith only [eq, (abs_le.mp h).1, (abs_le.mp hr).2,
    mul_le_mul_of_nonneg_left hw hn, mul_le_mul_of_nonneg_left hz ht]

-- d = conjugate denominator modulus, h = conjugate unknown modulus,
-- s = 1+|integer parameter|.  B bounds the three numerator coefficients.
theorem conjugateBound (d h s B c eps n t : ℝ)
    (hs : 0 < s) (_hc : 0 < c) (he : 0 < eps) (hB : 0 ≤ B)
    (hh : 0 ≤ h) (hd : c*s ≤ d)
    (massBound : eps*(n+t) ≤ 3*s)
    (num : d*h ≤ B*(1+n+t)) (hs1 : 1 ≤ s) :
    c*eps*h ≤ B*(eps+3) := by
  apply le_of_mul_le_mul_left _ hs
  have h1 := mul_le_mul_of_nonneg_right hd hh
  have h2 := mul_le_mul_of_nonneg_left (h1.trans num) he.le
  have h3 := mul_le_mul_of_nonneg_left massBound hB
  have h4 := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hB he.le)
  linarith only [h2,h3,h4]

theorem largeParameter (D M A : ℝ) (_ha : 0 ≤ A) (hm : 4*A+1 ≤ M)
    (triangle : M ≤ D+2*A) : 1+M ≤ 2*D := by
  linarith

-- The two mixed rows give the trace interval even in the dependent case.
theorem traceBox (U V W t i j d k : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ d) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hu : U+i*t+k ≤ d) (hv : V+j*(d-t)+k ≤ d) (sum : U+V=W) :
    W-d+k ≤ U ∧ U ≤ d-k := by
  constructor
  · linarith only [sum,hv,mul_nonneg hj (sub_nonneg.mpr ht')]
  · linarith only [hu,mul_nonneg hi ht]

-- H = Tr(1/(2a-j)), I = Tr(a/(2a-j)).
theorem determinant (a : ℝ) (H I j d : ℚ) (hd : d ≠ 0)
    (irr : ∀ q : ℚ, a ≠ (q:ℝ)) (rel : 2*I-j*H=d) :
    (I:ℝ)-a*(H:ℝ) ≠ 0 := by
  intro bad
  by_cases h : H = 0
  · rw [h] at bad rel
    simp at bad
    have iz : I = 0 := by exact_mod_cast bad
    rw [iz] at rel
    apply hd
    linarith
  · apply irr (I/H)
    rw [Rat.cast_div]
    exact (eq_div_iff (by exact_mod_cast h : (H:ℝ) ≠ 0)).2 (by linarith)

theorem solveSlope (H I a x y realRow traceRow : ℝ)
    (v : x+a*y=realRow) (tr : H*x+I*y=traceRow)
    (det : I-a*H ≠ 0) : y=(traceRow-H*realRow)/(I-a*H) := by
  apply (eq_div_iff det).2
  rw [← tr, ← v]
  ring

theorem solveOffset (H I a x y realRow traceRow : ℝ)
    (v : x+a*y=realRow) (tr : H*x+I*y=traceRow)
    (det : I-a*H ≠ 0) : x=(I*realRow-a*traceRow)/(I-a*H) := by
  apply (eq_div_iff det).2
  rw [← tr, ← v]
  ring

-- First departure before e+f, and the alternative response at e+f.
theorem earlyDigits (i j k : ℤ)
    (nonzero : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0) (hk : k=0) (same : i=j) :
    j ≠ 0 := by omega

theorem responseDigits (i j k : ℤ)
    (hj : j=0 ∨ j=1) : k ≠ 0 ∨ i ≠ j ∨ j ≠ 2 := by omega

-- Combine the real mass estimate and the conjugate inequality.
theorem height (m beta x r n w t z eps d h B c : ℝ)
    (hx : |x| ≤ 1) (hr : |r| ≤ 1) (hn : 0 ≤ n) (ht : 0 ≤ t)
    (hw : eps ≤ w) (hz : eps ≤ z) (hb : |2*beta| ≤ 2)
    (eq : (m-2*beta)*x = r-n*w-t*z)
    (hc : 0 < c) (he : 0 < eps) (hB : 0 ≤ B)
    (hh : 0 ≤ h) (hd : c*(1+|m|) ≤ d)
    (num : d*h ≤ B*(1+n+t)) :
    c*eps*h ≤ B*(eps+3) := by
  have hm := mass _ _ _ _ _ _ _ _ hx hr hn ht hw hz eq
  have bound : |m-2*beta| ≤ |m| + |2*beta| := abs_sub _ _
  have s := abs_nonneg m
  exact conjugateBound d h (1+|m|) B c eps n t (by linarith) hc he hB hh hd
    (by linarith) num (by linarith)

theorem eliminatePartner (u v w d i j k X Y Z a : ℝ)
    (hw : u+v=w)
    (rel : i*u+j*v+k*d=X+Y*a+Z*a^2) :
    (i-j)*u+k*d=X+Y*a+Z*a^2-j*w := by
  rw [← hw]
  linarith only [rel]

theorem combine (a u w d R l i j k X Y Z : ℝ)
    (third : d=R+(2*a-l)*u)
    (rel : i*u+j*(w-u)+k*d=X+Y*a+Z*a^2) :
    (2*k*a+(i-j-k*l))*u = X+Y*a+Z*a^2-j*w-k*R := by
  rw [third] at rel
  linarith only [rel]

theorem thirdRow (a u w d r m n : ℝ)
    (row : u*(1-a)+a*(w-u)+m*u+n*(w-u)+d=r) :
    d=(r-(a+n)*w)+(2*a-(1+m-n))*u := by
  linarith only [row]

end Letac.Palette

#print axioms Letac.Palette.splitRow
#print axioms Letac.Palette.otherSplit
#print axioms Letac.Palette.mass
#print axioms Letac.Palette.conjugateBound
#print axioms Letac.Palette.largeParameter
#print axioms Letac.Palette.traceBox
#print axioms Letac.Palette.determinant
#print axioms Letac.Palette.solveSlope
#print axioms Letac.Palette.solveOffset
#print axioms Letac.Palette.earlyDigits
#print axioms Letac.Palette.responseDigits
#print axioms Letac.Palette.height
#print axioms Letac.Palette.eliminatePartner
#print axioms Letac.Palette.combine
#print axioms Letac.Palette.thirdRow
