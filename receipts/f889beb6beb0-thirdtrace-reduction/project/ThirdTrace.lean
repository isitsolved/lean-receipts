import Mathlib.Data.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Letac.ThirdTrace

theorem reduction (a u : ℝ) :
    let b := 1-a
    let g := a*b
    let v := 1-g-u
    let w := 1-2*g
    let D := a*v+b*u
    let E := D+a*w
    D=a*(1-g)+(1-2*a)*u ∧ E=a*(2-3*g)+(1-2*a)*u ∧
    D=1-a*(1+b^2)+(2*a-1)*v ∧ E=1-(1+a)*g+(2*a-1)*v ∧
    D+a-E=2*a*g := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem trace (T A lam M i j r s z p U G D B L : ℤ)
    (hu : U=A-lam) (hg : G=(3*T-2)*lam-3*M)
    (hd : D=4-T*i-(4-T)*j-U*r-(4-2*lam-U)*s-(4-4*lam)*z-2*lam*p)
    (hb : 2*B=T+U-G-D)
    (hl : L=T*i+U*(r+1)+lam*(p+1-T)+M-B) :
    2*L=T*i-(4-T)*j+A*(r+s+1)-4*(s+z)+4-T+(T-1+s-r+4*z)*lam-M := by
  rw [hl]
  linear_combination -hb + hd + hg + (r+s+1)*hu

theorem reverseDigit (T L a j : ℤ) (ht : T=1 ∨ T=2)
    (ha : a=0 ∨ a=1) (hj : j=0 ∨ j=1)
    (he : (3-2*T)*(j-1)=T-L+(4-T)*a) :
    (L=1 ∨ L=2 ∨ L=4 ∨ L=4+(3-2*T)) ∧ (a=0 → L=1 ∨ L=2) := by
  rcases ht with rfl|rfl <;> rcases ha with rfl|rfl <;> rcases hj with rfl|rfl <;> omega

theorem counts (T p P s r z Z R S d : ℤ)
    (hd : 2*d=s-r+R-S) (hp : P=p+2*T-3-r-2*z+d+S+2*Z) :
    2*p+s+R+S=2*P-4*T+6+3*r+4*z-4*Z := by omega

theorem secondCount (d t i j J x K : ℤ)
    (h : 6*d*(i-j)=-(1+t)*(1-J-i+j)+2*x+K) :
    (6*d-1-t)*j=6*d*i+(1+t)*(1-J-i)-2*x-K := by
  linear_combination -h

theorem quadratic (A T h v m x y r i : ℤ) :
    (1+r)*x+2*y+(2-r-T)*(m*r+v)+(r+h)*(2*(2*A-3)-6*i)=
    -m*r^2+(x+(2-T)*m-v+2*(2*A-3)-6*i)*r+
    x+2*y+(2-T)*v+h*(2*(2*A-3)-6*i) := by ring

theorem negativeWeight (a b u c d x y : ℝ) (ha : 0<a) (hb : 0<b)
    (hab : a+b=1) (hu : 0<u) (hd : 0<d) (hc : 0≤c) (hx : 0≤x)
    (hy : 0≤y) (big : 1≤x ∨ 1≤y)
    (he : d*u=a*(a*b)-x*a-y*b-c*(a*b)) : False := by
  have h1 : a*b<a := by nlinarith
  have h2 : a*b<b := by nlinarith
  have h3 := mul_lt_mul_of_pos_right (show a<1 by linarith) (mul_pos ha hb)
  have h4 := mul_nonneg hc (mul_pos ha hb).le
  have h5 := mul_pos hd hu
  rcases big with h|h
  · linarith [mul_le_mul_of_nonneg_right h ha.le, mul_nonneg hy hb.le]
  · linarith [mul_le_mul_of_nonneg_right h hb.le, mul_nonneg hx ha.le]

theorem vanish (s S r d y N : ℤ) (hd : 2*d=s-r-S)
    (hy : y=S-s) (hn : 4*N=2*d*(s-1)-(1-s+r)*y)
    (h : r=0 ∨ (s=0 ∧ S=1)) : N=0 := by
  rcases h with hr|⟨hs,hS⟩
  · subst r
    have e : 4*N=0 := by linear_combination hn + (s-1)*hd - (1-s)*hy
    omega
  · subst s S
    have e : 4*N=0 := by linear_combination hn - hd - (1+r)*hy
    omega

theorem smallLast (T r d p c th N : ℤ)
    (h : 0=p+2*T-3-r+d+2) (hc : c=2*T-3-r+d)
    (hn : 4*N= -2*d-(1+r)) (ht : th=(1+r)*c-2*d*p) :
    th= -2*(1+r)+4*N*p := by
  linear_combination ht + (1+r)*hc - (1+r)*h - p*hn

theorem fourLow (d A X L : ℤ)
    (hd : 6≤d) (ha : A=1 ∨ A=2) (hl : 2≤L)
    (hx : 2*X=4*(2*d-4)+1-d*(2*A-3))
    (he : 6*L=24*A-6-X-4*(2*d-4)-4+2*d*A) : False := by
  rcases ha with rfl|rfl <;> omega

theorem fourHigh (d A X L : ℤ)
    (hd : 4≤d) (ha : A=1 ∨ A=2) (hl : L≤4)
    (hx : 2*X=6*(2*d-2)+1-d*(2*A-3))
    (he : 6*L=24*A-12+2*X-4+2*d*A) : False := by
  rcases ha with rfl|rfl <;> omega

theorem positiveD (l d M lam T A th a : ℝ)
    (hl : 1≤l) (hd : 2≤d) (ha : a<1/10) (ht : 1≤T) (hA : A≤2)
    (hm : 3*M=l*lam+T*th-d*A)
    (he : M< -5*d+a*lam+1/10) (hp : 1≤lam) : th<0 := by
  by_contra! h
  linarith [mul_le_mul_of_nonneg_left hA (show 0≤d by linarith),
    mul_le_mul_of_nonneg_left h (show 0≤T by linarith),
    mul_le_mul_of_nonneg_right hl (show 0≤lam by linarith),
    mul_le_mul_of_nonneg_right ha.le (show 0≤lam by linarith)]

theorem positiveImpossible (l c p d th X lam : ℝ)
    (hp : 0≤p) (hd : 0≤d) (ht : 2*th=l*c-d*p)
    (hx : X<1/10+max 0 (-c)) (hn : th<0)
    (he : lam=X+th) (h : 1≤lam)
    (hs : 2≤l ∨ 0≤c) : False := by
  rcases le_total 0 c with hc|hc
  · rw [max_eq_left (by linarith : -c≤0)] at hx
    linarith
  · rw [max_eq_right (by linarith : 0≤ -c)] at hx
    rcases hs with h2|h2
    · linarith [mul_le_mul_of_nonpos_right h2 hc,mul_nonneg hd hp]
    · linarith

theorem largeNegative (l lam M : ℝ)
    (hl : 9≤l) (hx : 9*l<20*lam)
    (he : 2≤M+2*l+3+(2-l)*lam-M) : False := by
  nlinarith [mul_nonneg (show 0≤l-9 by linarith) (show 0≤20*lam-9*l by linarith),
    mul_nonneg (show 0≤l-9 by linarith) (show 0≤l-9 by linarith)]

theorem smallNegative (l lam M : ℝ)
    (hl : 5≤l) (hx : 9*l<20*lam)
    (hm : 3*M≤(l+2)*lam+4)
    (he : 2≤M+l/5+5+(2-l)*lam) : l<7 ∧ lam<9 := by
  have h : (2*l-8)*lam≤3*l/5+13 := by linarith
  constructor
  · by_contra! e
    nlinarith [mul_nonneg (show 0≤l-7 by linarith) (show 0≤20*lam-9*l by linarith)]
  · by_contra! e
    nlinarith [mul_nonneg (show 0≤l-5 by linarith) (show 0≤lam-9 by linarith)]

theorem finalCut (l lam M i I p a b : ℝ)
    (hl : 0≤l) (hl' : l≤6) (hx : lam≤8)
    (hm : 3*M≤(l+2)*lam+4) (ha : 0<a) (hb : 9/10<b)
    (hi : i*a<1) (hI : I*a<1) (hp : p*(a*b)<1) (he : 1<a*M) :
    i<23 ∧ I<23 ∧ p<26 := by
  have m : M<23 := by
    linarith [mul_le_mul_of_nonneg_left hx (show 0≤l+2 by linarith)]
  have e : 1<23*a := by nlinarith
  refine ⟨?_,?_,?_⟩ <;> by_contra! h
  · nlinarith
  · nlinarith
  · linarith [mul_le_mul_of_nonneg_right h (mul_pos ha (show 0<b by linarith)).le,
      mul_le_mul_of_nonneg_left hb.le ha.le]

end Letac.ThirdTrace
#print axioms Letac.ThirdTrace.reduction
#print axioms Letac.ThirdTrace.trace
#print axioms Letac.ThirdTrace.reverseDigit
#print axioms Letac.ThirdTrace.counts
#print axioms Letac.ThirdTrace.secondCount
#print axioms Letac.ThirdTrace.quadratic
#print axioms Letac.ThirdTrace.negativeWeight
#print axioms Letac.ThirdTrace.vanish
#print axioms Letac.ThirdTrace.smallLast
#print axioms Letac.ThirdTrace.fourLow
#print axioms Letac.ThirdTrace.fourHigh
#print axioms Letac.ThirdTrace.positiveD
#print axioms Letac.ThirdTrace.positiveImpossible
#print axioms Letac.ThirdTrace.largeNegative
#print axioms Letac.ThirdTrace.smallNegative
#print axioms Letac.ThirdTrace.finalCut
