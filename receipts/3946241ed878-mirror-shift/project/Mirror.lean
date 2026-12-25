import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Letac.Mirror

theorem shift (a u v w E H i j r z p : ℝ) :
    let b := 1-a
    let g := a*b
    let y := u+E*a
    let q := w+H*b
    let M := i*a+j*b+r*u+z*w+p*g+a*v+b*u
    M=(i-E*r)*a+(j-H*z)*b+r*y+z*q+(p-E)*g+a*v+b*y ∧
    M+a*w=(i-E*r)*a+(j-H*z)*b+r*y+z*q+(p-E-H)*g+a*v+b*y+a*q := by
  dsimp
  constructor <;> ring

theorem firstCut (a y : ℝ) (ha : 0<a) (hb : a<1/8) (hy : a<y) :
    a<a*(1-a*(1-a))+(1-2*a)*y := by
  have g : a*(1-a)≤1/4 := by nlinarith [sq_nonneg (a-1/2)]
  nlinarith [mul_lt_mul_of_pos_left hy (show 0<1-2*a by linarith),
    mul_le_mul_of_nonneg_left g ha.le]

theorem nextCut (a w D p : ℝ) (ha : 0<a) (hb : a<1/8)
    (hd : 0<D) (hp : 1≤p) :
    a<D+a*w+p*(a*(1-a)) ∨ w≤a := by
  by_cases t : w≤a
  · exact Or.inr t
  left
  nlinarith [mul_le_mul_of_nonneg_right hp (mul_pos ha (show 0<1-a by linarith)).le]

theorem moderate (a n I P : ℝ) (lo : 1/8≤a) (hi : a<1/2)
    (mass : P*a*(1-a)<1) (pos : 0≤I) (wi : I*a<1)
    (est : n/2-9/2≤P+I) : I<8 ∧ n<46 := by
  have g : 7/64≤a*(1-a) := by nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0≤1/2-a by linarith)]
  have i : I<8 := by nlinarith
  have p : P<10 := by
    by_contra ht
    nlinarith [mul_le_mul_of_nonneg_left g (show 0≤P by linarith)]
  exact ⟨i, by linarith⟩

theorem small (a n I P : ℝ) (lo : 0<a) (hi : a<1/8)
    (mass : P*a*(1-a)<1) (wi : I*a<1)
    (est : n/2-9/2≤P+I) : n*a<11/2 := by
  have m : P*a<8/7 := by
    by_contra t
    nlinarith [mul_nonneg (show 0≤P*a-8/7 by linarith) (show 0≤1-a by linarith)]
  linarith [mul_le_mul_of_nonneg_right est lo.le]

theorem deltaUpper (a y E l c D : ℝ) (lo : 0<a) (hi : a<1/8)
    (p : 0≤c) (e : 1≤E) (h : E*a<y) (u : 1≤l)
    (eq : (l-2*a)*y=(c+a)*(a*(1-a))-(1+D)*a) :
    (l-1/4)*E < c-D := by
  apply lt_of_mul_lt_mul_right _ lo.le
  have r := mul_lt_mul_of_pos_left h (show 0<l-2*a by linarith)
  have t := mul_lt_mul_of_pos_right (show l-1/4<l-2*a by linarith)
      (mul_pos (show 0<E by linarith) lo)
  nlinarith only [r,t,eq,lo,hi,mul_nonneg p (sq_nonneg a),mul_pos lo (sq_pos_of_pos lo),
    mul_pos lo (show 0<1-a by linarith)]

theorem deltaLower (a y p D : ℝ) (lo : 0<a) (hi : a<1/8)
    (hp : 0≤p) (v : y<1-a*(1-a))
    (eq : (1-2*a)*y=1-(1+D)*a+(a-p)*(a*(1-a))) :
    1<D+p := by
  by_contra ht
  have h := mul_lt_mul_of_pos_left v (show 0<1-2*a by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_gt ht) lo.le,h,eq,
    mul_nonneg hp (sq_nonneg a), mul_pos lo (show 0<1-2*a by linarith),
    mul_pos lo (sq_pos_of_pos lo)]

theorem determinantCases (s r R S Z N : ℤ)
    (b : 0≤s ∧ s≤1) (c : 0≤r ∧ r≤1) (d : 0≤R ∧ 0≤S ∧ 0≤Z)
    (h : -11≤N ∧ N≤11)
    (eq : 4*N=(-r+R-S)*(s-1)-(1+r)*(-s+S+Z)) :
    (s=0 ∧ r=0 ∧ R+Z≤44) ∨ (s=0 ∧ r=1 ∧ R+S+2*Z≤45) ∨
    (s=1 ∧ S+Z≤45) := by
  have hs : s=0 ∨ s=1 := by omega
  have hr : r=0 ∨ r=1 := by omega
  rcases hs with hs|hs <;> rcases hr with hr|hr <;> subst s <;> subst r <;> omega

theorem eliminateI (I m n c : ℝ) (lo : 0≤I) (h : 1≤n)
    (p : c≤8) (q : 12*n*I < m+c*I+36) :
    (12*n-c)*I<m+36 ∧ 4*I<m+36 := by
  constructor <;> nlinarith

theorem negRoot (a I N M K : ℝ) (lo : 0<a) (wi : I*a<1) (p : N<0)
    (q : K*a<3) (eq : N=M*a-K*a^2) : (-N)*I < -M+3 := by
  apply lt_of_mul_lt_mul_right _ lo.le
  nlinarith only [eq,mul_lt_mul_of_neg_left wi p, mul_lt_mul_of_pos_right q lo]

theorem opposite (q j a : ℝ) (ha : 0<a) (hb : a<1) (hj : 0≤j) (hq : -9/2≤q)
    (mass : j*(1-a)+q*(a*(1-a))≤(2+a)*(a*(1-a))) :
    q<3 ∧ j<8 := by
  have t : j+q*a≤(2+a)*a := by
    apply le_of_mul_le_mul_right _ (show 0<1-a by linarith)
    linarith only [mass]
  constructor <;> nlinarith

theorem digit (T L U J : ℤ) (t : 1≤T ∧ T≤2) (u : 0≤U ∧ U≤1) (j : 0≤J ∧ J≤1)
    (eq : (3-2*T)*(J-1)=T-2*L-T*U ∨ (3-2*T)*(J-U)=2*L-T+T*U) :
    L=0 ∨ L=1 := by
  have d : T=1 ∨ T=2 := by omega
  rcases d with d|d <;> subst T <;> omega

theorem sharedIndex (f x h y : ℕ) (u : f<h) (v : 0<y)
    (eq : 2*f+x=2*h+y) : 2*(h-f)<x ∧ y<x ∧ h+y<f+x := by omega

theorem pureRow (i j r s z p E : ℕ) (coef : s+z+j=1)
    (primary : i=E*s+j) (secondary : r=s) (pairs : p=s+2*z)
    (hz : 0<z) : i=0 ∧ j=0 ∧ r=0 ∧ s=0 ∧ p=2 ∧ z=1 := by
  have t : s=0 := by omega
  rw [t, Nat.mul_zero] at primary
  omega

theorem nextZero (a E u : ℝ) (ha : 0<a) (hb : a<1/8) (hu : 0<u)
    (he : E≤4) :
    a < a*(1-a*(1-a)-E*a)+(1-2*a)*u+a*(1-2*a*(1-a)) := by
  have g : a*(1-a)<1/8 := by nlinarith
  have d : 1-3*(a*(1-a))-E*a>0 := by nlinarith
  nlinarith only [mul_pos ha d, mul_pos (show 0<1-2*a by linarith) hu]

theorem boundLast (a Z : ℝ) (lo : 0<a) (hi : a<1/8) (p : 0≤Z)
    (q : Z*(1-2*a*(1-a))<4+2*(1/8+3/2*(11/2+1/8)/2)) :
    Z<21 := by
  have g : 3/4≤1-2*a*(1-a) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left g p]

end Letac.Mirror
#print axioms Letac.Mirror.shift
#print axioms Letac.Mirror.firstCut
#print axioms Letac.Mirror.nextCut
#print axioms Letac.Mirror.moderate
#print axioms Letac.Mirror.small
#print axioms Letac.Mirror.deltaUpper
#print axioms Letac.Mirror.deltaLower
#print axioms Letac.Mirror.determinantCases
#print axioms Letac.Mirror.eliminateI
#print axioms Letac.Mirror.negRoot
#print axioms Letac.Mirror.opposite
#print axioms Letac.Mirror.digit
#print axioms Letac.Mirror.sharedIndex
#print axioms Letac.Mirror.pureRow
#print axioms Letac.Mirror.nextZero
#print axioms Letac.Mirror.boundLast
