import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Letac.Stride
set_option maxHeartbeats 900000

def bit (a : ℤ) := 0 ≤ a ∧ a ≤ 1

-- The two off-grid coordinates at h and h+f.
theorem eliminate (k t r s z : ℤ)
    (hq : r + s = 2*t) (hc : (2*k-1)*z = 2*r + (2*k-3)*t) :
    2*s + (2*k-1)*z = (2*k+1)*t := by
  linarith

theorem noPrediction (k s z q : ℤ) (hk : bit k) (hs : bit s) (hz : bit z) (hq : bit q)
    (eq : 2*s + (2*k-1)*z = (2*k+1)*q) : s = q ∧ z = q := by
  unfold bit at *
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl <;> norm_num at eq <;> omega

theorem copied (s z q : ℤ) (hs : -1 ≤ s ∧ s ≤ 1)
    (hz : -1 ≤ z ∧ z ≤ 1) (eq : 2*s+z=3*q) :
    s=q ∧ z=q := by omega

-- k=0. Denote by H the RJ count at e+2f and by d the FQ count at e+f.
theorem otherCubic (T r w : ℤ) (tr : T=1 ∨ T=2) (hr : bit r) (hw : bit w)
    (four : 1-r + (3-r-T) - w = 0) : r = 1 := by
  unfold bit at *
  omega

theorem otherSquare (r d H : ℤ)
    (eq : H-r+d-(d+1)-d=0) : H = r+d+1 := by omega

theorem otherImpossible (T r w d H PS RQ FW : ℤ)
    (tr : T=1 ∨ T=2) (hr : bit r) (hw : bit w)
    (four : 1-r + (3-r-T) - w = 0)
    (diff : H-r+d-(d+1)-d=0)
    (ps : PS=d+1) (rq : RQ=H+r) (fw : d ≤ FW)
    (last : PS-RQ+2*(3-r-T)+(T-2+d)-FW=0) : False := by
  have := otherCubic T r w tr hr hw four
  have := otherSquare r d H diff
  omega

-- k=1. The square and affine coordinates of the difference of two rows.
theorem firstSquare (x r l : ℤ) (hx : bit x) (hr : bit r) (hl : 0 ≤ l)
    (eq : x+l-r-l-1-l=0) : x=1 ∧ r=0 ∧ l=0 := by
  unfold bit at *
  omega

theorem firstSingles (i j p q : ℤ) (hi : 0 ≤ p) (hj : 0 ≤ j)
    (unique : i=0 ∨ j=0) (c : q=j) (a : p-i-q+j+1=0) :
    i=p+1 ∧ j=0 ∧ q=0 := by omega

theorem firstCubic (T w z : ℤ) (tr : T=1 ∨ T=2) (hw : 0 ≤ w)
    (four : -1+T+w=0) (last : -2+2*T+(T-2)+z=0) :
    T=1 ∧ w=0 ∧ z=1 := by omega

-- N=m(0), D=m(1), L is the coefficient of X².
structure Rows where
  N : ℤ
  D : ℤ
  L : ℤ
  i : ℤ
  x : ℤ
  y : ℤ
  P : ℤ
  p : ℤ
  q : ℤ
  r : ℤ
  s' : ℤ
  j' : ℤ
  u' : ℤ
  n0 : N ≠ 0
  d1 : D ≠ 0
  hi : 1 ≤ i
  bx : bit x
  by' : bit y
  bp : bit P
  sj : 0 ≤ s'
  jj : 0 ≤ j'
  uu : 0 ≤ u'
  disj : p=0 ∨ q=0
  shift : r=x+i-P
  const4 : q+y-N=1
  square4 : -i+1-(i+1)-L+r+y=0
  eval4 : p+r+1-i-D=1
  constE : j'+s'+1-3*N=1
  evalE : u'+(1-i)+2*(1-i-D)-D=1

theorem integerRows (c : Rows) :
    1 ≤ c.N ∧ c.L ≤ 1 ∧
    (c.D=1 ∨ (c.D= -1 ∧ 2 ≤ c.i ∧ c.L ≤ -1)) := by
  have hx := c.bx
  have hy := c.by'
  have hp := c.bp
  unfold bit at hx hy hp
  have h0 := c.n0
  have h1 := c.d1
  have ht := c.hi
  have hs := c.sj
  have hj := c.jj
  have hu := c.uu
  have hh := c.disj
  have hr := c.shift
  have hc := c.const4
  have hv := c.square4
  have he := c.eval4
  have hf := c.constE
  have hg := c.evalE
  have hN : 1 ≤ c.N := by omega
  have hP : c.p = 0 := by omega
  have hD : c.D = c.x-c.P := by omega
  have hL : c.L = c.y+c.D-c.i := by omega
  omega

theorem smallRoot (a i : ℝ) (ha : 0 < a) (hb : a < 1)
    (hi : 2 ≤ i) (hw : 0 < 1-(i+1)*a+a^3) : a < 1-a := by
  have h := mul_lt_mul_of_pos_left hb ha
  have h' := mul_lt_mul_of_pos_left h ha
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) ha.le]

theorem polynomialSign (a N D L i : ℝ)
    (ha : 0 < a) (hb : a < 1) (hn : 1 ≤ N) (hl : L ≤ 1)
    (hd : D=1 ∨ (D= -1 ∧ 2 ≤ i ∧ L ≤ -1))
    (hw : 0 < 1-(i+1)*a+a^3) :
    0 < a^4-a^3+L*a^2-(L+N-D)*a+N := by
  have b : 0 < 1-a := by linarith
  have h := mul_lt_mul_of_pos_left hb ha
  have h' := mul_lt_mul_of_pos_left h ha
  have h3 : a^3 < a := by nlinarith
  have m := mul_pos b (show 0 < N-a^3 by linarith)
  rcases hd with hd | ⟨hd,hi,hl'⟩
  · rw [hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (mul_pos ha b).le]
  · have hs := smallRoot a i ha hb hi hw
    rw [hd]
    have hn' := mul_nonneg (sub_nonneg.mpr hn) b.le
    nlinarith [mul_nonneg (show 0 ≤ -1-L by linarith) (mul_pos ha b).le,
        mul_pos b (sub_pos.mpr h3)]

theorem firstImpossible (c : Rows) (a : ℝ) (ha : 0 < a) (hb : a < 1)
    (hw : 0 < 1-((c.i:ℝ)+1)*a+a^3)
    (root : a^4-a^3+c.L*a^2-((c.L:ℝ)+c.N-c.D)*a+c.N=0) : False := by
  obtain ⟨hn,hl,hd⟩ := integerRows c
  have pos := polynomialSign a c.N c.D c.L c.i ha hb (by exact_mod_cast hn)
    (by exact_mod_cast hl) (by exact_mod_cast hd) hw
  exact (ne_of_gt pos) root

end Letac.Stride
#print axioms Letac.Stride.eliminate
#print axioms Letac.Stride.noPrediction
#print axioms Letac.Stride.copied
#print axioms Letac.Stride.otherCubic
#print axioms Letac.Stride.otherSquare
#print axioms Letac.Stride.otherImpossible
#print axioms Letac.Stride.firstSquare
#print axioms Letac.Stride.firstSingles
#print axioms Letac.Stride.firstCubic
#print axioms Letac.Stride.integerRows
#print axioms Letac.Stride.smallRoot
#print axioms Letac.Stride.polynomialSign
#print axioms Letac.Stride.firstImpossible
