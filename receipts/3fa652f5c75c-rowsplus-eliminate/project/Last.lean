import Rows

namespace Letac.Last

theorem eliminate (T L U d c X y w a0 A H : ℝ)
    (traceU : A=U+L) (cc : 2*c=2*T-3+a0+d) (diff : H=L-X)
    (identity : 3*d*w=(2*T-3-3*a0)*X+2*y+4*L*c+2*d*U-2*(3*T-5)*L-3*d) :
    3*d*w=(1-a0)*X+2*y+(4+2*a0-2*T)*H+d*(2*A-3) := by
  subst A
  subst H
  linear_combination identity + 2*L*cc

theorem big (a u : ℝ) 
    (hv : 0<1-a*(1-a)-u) (h : 1/2≤a) :
    1-(1+a)*(a*(1-a)) ≤ a*(2-3*a*(1-a))+(1-2*a)*u := by
  nlinarith [mul_nonneg (show 0≤2*a-1 by linarith) hv.le]

theorem boundLarge (a j : ℝ) (ha : 0<a) (hb : a<1)
    (row : j*(1-a)≤(1+a)*(a*(1-a))) : j<2 := by
  by_contra ht
  have h : 2≤j := le_of_not_gt ht
  have u : (1+a)*a<2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_right u (show 0<1-a by linarith)]

theorem withSecondary (a u i : ℝ) (ha : 0<a)
    (hv : 0<1-a*(1-a)-u)
    (row : a*(2-3*a*(1-a))+(1-2*a)*u+(1-a*(1-a)-u)+i*a ≤ 1) :
    i<2 := by
  have g : a*(1-a)≤1/4 := by nlinarith [sq_nonneg (a-1/2)]
  by_contra ht
  have h : 2≤i := le_of_not_gt ht
  nlinarith [mul_pos ha hv, mul_le_mul_of_nonneg_left g ha.le]

theorem smallRoot (a : ℝ) (h : a<1/2)
    (bound : 6*(a*(1-a))<1) : a<1/4 := by
  by_contra ht
  have k := le_of_not_gt ht
  nlinarith [mul_nonneg (show 0≤a-1/4 by linarith) (show 0≤1/2-a by linarith)]

theorem sharedEndpoint (j s z J S Z N a0 : ℤ)
    (first : j+s+z=1)
    (endp : 4*N= -(1-a0)*(J+S+Z-j-s-z))
    (nz : N ≠ 0) (lo : -1≤a0) (hi : a0≤1)
    (bj : 0≤J ∧ J≤1) (bz : 0≤Z ∧ Z≤1) (bs : 0≤S) :
    1≤S := by
  have cases : a0= -1 ∨ a0=0 ∨ a0=1 := by omega
  rcases cases with g|g|g <;> subst a0 <;> omega

theorem largeSlope (d : ℝ) (T U p : ℝ)
    (hd : 1<d) (lo : 1≤T) (hi : T≤2) (u : U=0 ∨ U= -1)
    (b : p=0 ∨ p=1) :
    let theta := ((2*T-3+U+d)/2)*(1-U)/2-d*p/2
    (-(d+1)/2 ≤ theta ∧ theta ≤ (d+1)/2) := by
  dsimp
  rcases u with h|h <;> rcases b with j|j <;> subst p <;> subst U <;> constructor <;> linarith

theorem largeContradiction (d i X K theta A u0 : ℝ)
    (d0 : 1<d) (ii : 1≤i) (xx : X≤0) (u : u0≤0) (a : A≤2)
    (hl : -(d+1)/2≤theta) (hu : theta≤(d+1)/2)
    (kl : -2≤K) (ku : K≤2)
    (eq : 3*d*i=(1-u0)*X+K*theta+d*(2*A-3)) : False := by
  have b : K*theta≤d+1 := by
    rcases le_total theta 0 with l|l
    · nlinarith
    · nlinarith
  nlinarith

theorem finiteSecondary (T u0 d s z R S Z p q : ℤ)
    (t : 1≤T) (u : -1≤u0 ∧ u0≤1)
    (ss : 0≤s ∧ 0≤z ∧ s+z≤1) (rs : 0≤R ∧ 0≤S)
    (zz : 0≤Z) (pp : 0≤p) (qq : q≤5)
    (dd : 2*d=u0-S+R)
    (offset : q=p+2*T-3+u0+d-s-2*z+S+2*Z) :
    R+S≤19 ∧ -10≤d ∧ d≤10 := by omega

theorem countGap (q q1 t t1 X : ℤ) (q0 : 0≤q)
    (l : 0≤q1) (h : q1≤q+3) (a : 0≤t ∧ t≤1)
    (b : 0≤t1 ∧ t1≤1)
    (eq : X=q1-t1-q+t+1 ∨ X=t1-q1-t+q+1) :
    -(q+5)≤X ∧ X≤q+5 := by omega

end Letac.Last
#print axioms Letac.Last.eliminate
#print axioms Letac.Last.big
#print axioms Letac.Last.boundLarge
#print axioms Letac.Last.withSecondary
#print axioms Letac.Last.smallRoot
#print axioms Letac.Last.sharedEndpoint
#print axioms Letac.Last.largeSlope
#print axioms Letac.Last.largeContradiction
#print axioms Letac.Last.finiteSecondary
#print axioms Letac.Last.countGap
