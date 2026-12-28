import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Letac.Opposite
set_option maxHeartbeats 1800000

theorem first (t v e U i j r s z p : ℝ)
    (row : i*(1-t)+j*t+r*(t^2-v)+s*v+z*(1-U*t+2*t^2-e*(t^2-v))
      +p*t*(1-t)+(1-t)*v+t*(t^2-v)=1) :
    2*t*v=i+z-1-(U*z+i-j-p)*t-(p-r-(2-e)*z)*t^2-(r-s-e*z-1)*v+t^3 := by
  linear_combination -row

theorem change (t v e U i j r s z p : ℝ)
    (row : i*(1-t)+j*t+r*(t^2-v)+s*v+z*(1-U*t+2*t^2-e*(t^2-v))
      +p*t*(1-t)+(1-t)*v+t*(t^2-v)+(1-t)*(1-U*t+2*t^2-e*(t^2-v))
      +e*t*(t^2-v)=1) :
    (1+e)*2*t*v=i+z-(U*z+i-j-p+U+1)*t-(p-r-(2-e)*z-U-(2-e))*t^2-
      (r-s-e*z-(1+e))*v+((1+e)-(2-e))*t^3 := by
  linear_combination -row

theorem subtract (q q₁ b b₁ y y₁ L L₁ k h t v : ℝ)
    (r : 2*t*v=q-b*t-y*t^2-L*v+t^3)
    (s : k*2*t*v=q₁-b₁*t-y₁*t^2-L₁*v+(k-h)*t^3) :
    (L₁-k*L)*v= -(k*q-q₁)-(b₁-k*b)*t+(k*y-y₁)*t^2-h*t^3 := by
  linear_combination s - k*r

theorem multiplication (t v d c m E T W M N q b y L : ℝ)
    (g : d*v= -E-m*t+(1+c)*t^2-t^3)
    (r : 2*t*v=q-b*t-y*t^2-L*v+t^3)
    (f : t^4-T*t^3+(W+2*T-3)*t^2-M*t+N=0) :
    2*N-L*E-q*d+(d*b-L*m-2*(E+M))*t+
    (d*y+L*(1+c)-2*m+2*(W+2*T-3))*t^2+(2*c-L-d-2*(T-1))*t^3=0 := by
  linear_combination d*r + 2*f - (2*t+L)*g

theorem correctY (c d m y L W T : ℤ)
    (h : 2*c=L+d+2*(T-1))
    (r : d*y+L*(1+c)-2*m+2*(W+2*T-3)=0) :
    d*(y-1)=2*(m-W-T+2)-(L+2)*c := by
  linear_combination r+h

theorem square (d c m T W r s z e p L : ℝ)
    (h : 2*c=L+d+2*(T-1)) (l : L=r-s-e*z-1)
    (y : d*(p-r-(2-e)*z-1)=2*(m-W-T+2)-(L+2)*c) :
    d*(r+s+(4-e)*z+1-2*p)=(L+T)^2-T^2+8*T-12+4*W-4*m := by
  linear_combination -2*y+(L+2)*h+d*l

theorem cubic (d c m T W M A L E : ℝ)
    (h : 2*c=L+d+2*(T-1))
    (tr : d*(4-A-W)= -4*E-T*m+(1+c)*(T-2*W)-
      (T-3*(T-2)-3*T*W+3*M)) :
    3*M=(T-L)*W+T*(c-m)+3*(T-2)-(4-A)*d-4*E := by
  linear_combination tr-W*h

theorem firstTrace (T R A W M e i j r s z H au J L : ℝ)
    (lr : L=r-s-e*z-1)
    (tr : 2*au=R*i+T*j+(r+1)*(A-R-W)+s*(4-A-W)+
      z*(4-H*T-4*W-e*(A-R-W))+(4-3*R)*W+3*(T-2+2*W-M)-4)
    (jj : J=R*i+(A-R-W)*(r+1)+W-au+(1-R)*W+(T-2+2*W-M)) :
    (4+R-2*A)*s=M+(A-R-W)*(L+2)+R*i-T*j+
      (T*H-4+4*W+2*e*(A-R-W))*z+6-T+(R-2)*W-2*J := by
  linear_combination (R+W-A)*lr-tr+2*jj

theorem scaledCubic (T W A t n Y m M C g : ℝ)
    (hm : 2*m=Y+t*(n*(T-2*t)+g))
    (hc : 6*M=(T-2*W)*Y+t*(T-8+2*A+2*n*C-2*T*m)) :
    (T-2*W-T*t)*Y=6*M-t*(T-8+2*A+2*n*C-T*t*(n*(T-2*t)+g)) := by
  linear_combination -hc+T*t*hm

theorem bound (Y q : ℝ) (hy : Y^2 ≤ 9+Y+q) (hq : 3*q ≤ 5*Y+32) :
    Y < 7 ∧ q < 24 := by
  have hb : Y < 7 := by
    by_contra! h
    nlinarith [sq_nonneg (Y-7)]
  exact ⟨hb, by linarith⟩


theorem fourth (t v e U L i j r s z p mu nu : ℝ)
    (mass : i*(1-t)+j*t+r*(t^2-v)+s*v+z*(1-U*t+2*t^2-e*(t^2-v))+
      p*t*(1-t)+mu*(1-t)*v+(mu+e*nu+L)*t*(t^2-v)+
      nu*(1-t)*(1-U*t+2*t^2-e*(t^2-v))+(t^2-v)*v=1) :
    (t^2-v)*v+L*t*(t^2-v)=1-(i*(1-t)+j*t+r*(t^2-v)+s*v+
      z*(1-U*t+2*t^2-e*(t^2-v))+p*t*(1-t))-
      mu*((1-t)*v+t*(t^2-v))-nu*((1-t)*(1-U*t+2*t^2-e*(t^2-v))+e*t*(t^2-v)) := by
  linear_combination mass

theorem fourthDivisor (d D p₀ p₁ p₂ Z f : ℤ)
    (a : -2*d*Z=p₀-D*p₁+D^2*p₂-p₂^2*d)
    (b : f=d*(p₀-D*p₁+D^2*p₂)) :
    d^2 ∣ f := by
  refine ⟨p₂^2-2*Z, ?_⟩
  linear_combination b - d*a

theorem removeM (D T C M d E r s : ℤ)
    (h₁ : -4*E=d*r+D^3+2*T*D^2+4*C*D+8*M)
    (h₂ : -4*D^3-6*T*D^2-8*C*D-8*M=d*s) :
    3*D^3+4*T*D^2+4*C*D-4*E=d*(r-s) := by
  linear_combination h₁-h₂

theorem transfer (D T C d E b k r : ℤ)
    (h : 3*D^3+4*T*D^2+4*C*D-4*E=d*r)
    (g : E*D-b=d*k) :
    d ∣ 3*b^3+4*T*b^2*E+4*C*b*E^2-4*E^4 := by
  let Z := 3*((E*D)^2+E*D*b+b^2)+4*T*E*(E*D+b)+4*C*E^2
  refine ⟨E^3*r-k*Z, ?_⟩
  unfold Z
  linear_combination E^3*h-(3*((E*D)^2+E*D*b+b^2)+4*T*E*(E*D+b)+4*C*E^2)*g

theorem transferSquare (D T C M N d E b k r s : ℤ)
    (h : D^4+2*T*D^3+4*C*D^2+8*M*D+16*N=d^2*r)
    (g : -4*D^3-6*T*D^2-8*C*D-8*M=d*s) (a : b=E*D-d*k) :
    d^2 ∣ b^4+2*T*b^3*E+4*C*b^2*E^2+8*M*b*E^3+16*N*E^4 := by
  refine ⟨E^4*r+k*E^3*s+k^2*(E^2*(6*D^2+6*T*D+4*C)-
    d*k*E*(4*D+2*T)+d^2*k^2), ?_⟩
  rw [a]
  linear_combination E^4*h+d*k*E^3*g

theorem singular (r T C M E : ℤ)
    (h : E=2*r*(3*r^2+2*T*r+C)) :
    (2*r*E)^4+2*T*(2*r*E)^3*E+4*C*(2*r*E)^2*E^2+
       8*M*(2*r*E)*E^3+8*r*E*E^4=
       16*r*E^4*(M+4*r^3+3*T*r^2+2*C*r) := by
  linear_combination 8*r*E^4*h


theorem eliminateLimit (K P u m R X Y T : ℝ)
    (h : 2*u=P-K)
    (h₁ : 2*m=K*R^2-P*R-2*T*X)
    (h₂ : 6*m=P*R-K+2*T*Y)
    (h₃ : 2*m=u*(R+1)) (h₄ : X+R*Y=0) :
    u*(R^2-1)=0 := by
  linear_combination -h₁ + R*h₂ + (1-3*R)*h₃ + 2*T*h₄ - (R+R^2)*h

theorem normPair (d J E M N q L b m : ℝ)
    (h₁ : d*b=L*m+2*(E+M)) (h₂ : 2*N=L*E+q*d)
    (h₃ : J=E*b+q*m) : d*J=2*(E^2+N*m+E*M) := by
  linear_combination d*h₃+E*h₁-m*h₂

theorem diagonalInteger (d L x T c m W y : ℤ)
    (h : d*(y-1)=2*(m-W-T+2)-(L+2)*c)
    (j : 2*c=L+d+2*(T-1)) (k : x=L-d) :
    d ∣ x^2+2*T*x+8*T-12+4*W-4*m := by
  rw [k]
  refine ⟨-2*(y-1)-3*L+d-2-2*T, ?_⟩
  linear_combination 2*h-(L+2)*j

theorem translatedSquare (D T C M N d r s : ℤ)
    (h : D^4+2*T*D^3+4*C*D^2+8*M*D+16*N=d^2*r)
    (g : -4*D^3-6*T*D^2-8*C*D-8*M=d*s) :
    d^2 ∣ (D-2*d)^4+2*T*(D-2*d)^3+4*C*(D-2*d)^2+8*M*(D-2*d)+16*N := by
  simpa using transferSquare D T C M N d 1 (D-2*d) 2 r s h g (by ring)

theorem finalLimit (n a h b M m p : ℝ) (ha : 3 ≤ a)
    (hb : 0 < b) (hh : 0 < h) (hn : 0 < n) (hp : 6*p ≤ n)
    (first : M=a*b-p)
    (second : 2*a*m=(2-a)*n+4*a*b-3*a*M)
    (last : 8*h*a*m=(4*h+8*a)*n) : False := by
  have ha' : 0 < a := by linarith
  have hm : 2*a*m < n := by
    rw [second, first]
    nlinarith [mul_le_mul_of_nonneg_left hp ha'.le,
      mul_le_mul_of_nonneg_right ha hn.le,
      mul_le_mul_of_nonneg_right ha (mul_pos ha' hb).le, mul_pos ha' hb]
  nlinarith [mul_lt_mul_of_pos_left hm hh, mul_pos ha' hn]

theorem auxiliaryExpansion (t U v d E m c : ℝ)
    (hv : d*v = -E-m*t+(1+c)*t^2-t^3) :
    (1-t)*(1-U*t+2*t^2) =
    1+2*E+(2*m-U-1)*t+(U-2*c)*t^2+2*d*v := by
  linear_combination -2*hv

theorem auxiliaryBound (S U L d T E p z i c r s : ℝ)
    (ht : 2*c=L+d+2*(T-1))
    (hi : i ≤ 1) (hz : z+i = -2-6*E)
    (hr : r+2*z=p+3*(2*c-U))
    (hs : s+2*z=p+3*(2*c-2*d-U))
    (h₁ : 0 ≤ r) (h₂ : 0 ≤ s)
    (hp : p < 3*U-2*S+1) :
    2*S-7-12*E < 3*(L-|d|+2*T-2) := by
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hd]
    linarith
  · rw [abs_of_nonpos hd]
    linarith

theorem auxiliaryLimit (l v R t M : ℝ)
    (ht : t < 0) (hv : 0 < v) (hb : v-4*t ≤ l)
    (hr : 4 ≤ R ∨ R ≤ -6)
    (h₁ : l*t+v=0) (h₂ : 3*M= -l+R*t)
    (h₃ : 2*M= -l-v-4*t) (h₄ : M-l+4+R=0) : False := by
  have hl : 0 < l := by linarith
  have hm : 0 < 1+t := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hl.le h]
  have he : (t+1)*(R*t-R-4)=0 := by
    linear_combination 4*h₁ + (3-t)*h₂ - 4*h₃ + (3*t-1)*h₄
  have h := (mul_eq_zero.mp he).resolve_left (by linarith : t+1 ≠ 0)
  rcases hr with hr | hr <;> nlinarith

theorem smallCubic (T A L d E S t N M m m' W k : ℝ)
    (h : 3*M=(T-L)*W+T*((L+d)/2+T-1-m)+3*(T-2)-(4-A)*d+4*E)
    (hm : m=E*S+m') (hk : M=N*S+W*t+k) :
    (L-T+3*t)*W= -(3*N+T*E)*S+(T*L-(8-T-2*A)*d)/2+
      T*(T-1)+3*(T-2)+4*E-T*m'-3*k := by
  linear_combination h-T*hm-3*hk

theorem smallNegative (L W x E S : ℝ) (hl : 96 ≤ L)
    (hx : 0 ≤ x) (he : 0 ≤ E)
    (ha : 2*S ≤ 3*(L+7-x-4*E))
    (hs : 4*W ≤ -L^2+2*x*S+4*E*S+2*(L+7)) :
    W < -L := by
  have hp : 0 ≤ x+2*E := by linarith
  have hb : 2*x*S+4*E*S ≤ 3*(L+7)^2/4 := by
    nlinarith [mul_le_mul_of_nonneg_right ha hp,
      sq_nonneg (L+7-2*(x+2*E)), mul_nonneg he hp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ L by linarith)]

theorem smallChange (J M D B W R T delta i L d E u eps : ℝ)
    (hr : R=4-T) (hd : D=B-W)
    (h : J=R*i+D*(delta-4*E+2*i+L+d+2*(T-1))+W*delta+
      2*((1-R)*W+T-2+2*W-M))
    (hj : J=2*W-R-B*u+eps) :
    2*M=D*(L+d-4*E+2*i)+B*(delta+2*T-2+u)-2*W+T+R*i-eps := by
  subst R
  subst D
  linarith

theorem negativeElimination (l d e a m M i z : ℝ)
    (hc : 3*M = a*(l-3)+(3*l-d)/2+9+4*e-3*m)
    (hh : 2*M = (1+a)*(l+d-4*e+2*i)+z+2*a+7+i) :
    0 = a*(l+3*d-12*e+6*i+12)+4*d-20*e+6*m+9*i+3*z+3 := by
  linear_combination 3*hh-2*hc

theorem positiveElimination (x d e a m M i z : ℝ)
    (hc : 3*M = -(a-1)*x-(a+1)*d+2*(a+1)+4*e-2*m)
    (hh : 2*M = -(1+a)*(x+2*d-4*e)+z-2*a*(1+i)) :
    4*m = (a+5)*x+4*(a+1)*d-(12*a+4)*e+(6*i+10)*a+4-3*z := by
  linear_combination 2*hc-3*hh

theorem positiveJoint (x d e a m M i I z n q b p s j : ℝ)
    (hn : d*q=(x+d)*e-2*n)
    (hb : d*b=(x+d)*m-2*e+2*M)
    (hs : d*(2*s+x+d+2+4*(q+1-i)-2*p) =
      (x+d)^2+4*(x+d)+4+4*a-4*m)
    (ht : 4*s=M-(a+1)*(x+d+2)+2*b+2*p+(4*a-8)*(q+1-i)+4-2*j)
    (hh : 2*M = -(1+a)*(x+2*d-4*e)+z-2*a*(1+I))
    (hr : 4*m = (a+5)*x+4*(a+1)*d-(12*a+4)*e+(6*I+10)*a+4-3*z) :
    (1+a)*x*(x+2*d-4*e) =
      d*((-4*I+8*i-20)*a+4*j-8+2*z+4*p)+
      x*((-6*I-10)*a-4+3*z)+(32*a+8)*e-16*a*(1+I)+16*n*a+8*z := by
  linear_combination 4*hs-2*d*ht-4*hb-8*a*hn-(d+4)*hh-(x+d+4)*hr

theorem positiveRounding (a n e k t c y m d u M : ℝ)
    (ht : t ≠ 0) (hk : k=t*c)
    (hu : u=4*(e^2-n*m-e*k))
    (hc : (a-1)*y=3*n-2*e+t*(2*(a+1)+4*e-2*m-3*k-(a+1)*d))
    (hm : 2*m=y+t*(2*d*M+4-2*t))
    (he : (a-1)*(4*e^2-u)=2*n*(3*n-2*e)) :
    n*d*((a+1)-2*(a-1)*M)=n*(2*(a+1)+4*e-3*k+(a-1)*(4-2*t))-
      (4*e^2-u)/2+2*e*k+2*(a-1)*e*c := by
  apply mul_left_cancel₀ ht
  linear_combination n*hc+n*(a-1)*hm-he/2-(a-1+t)*hu/2+2*(a-1)*e*hk

theorem activeComparison (J M B W R T delta i L d E : ℝ)
    (hr : R = 4-T)
    (h : J = R*i+(B-W)*(delta-4*E+2*i+L+d+2*(T-1))+W*delta+
      2*((1-R)*W+T-2+2*W-M)) :
    2*M = (B-W)*(L+d-4*E+2*i)+B*(delta+2*T-2)+2*(T-2)+R*i-J := by
  subst R
  linarith

theorem zeroLift (x d E n S t u m m' M c : ℝ)
    (hs : t*S=1) (hn : E=3*n) (hk : M= -n*S+t*c)
    (hc : 3*M=x-d+2+4*E-2*m)
    (hm : m=E*S+m') (hr : 2*m'=t*(x+2*d*u+4-2*t))
    (hj : 2*m+6*M=E) :
    d*(1+2*u)+2-3*E-2*t+(6-3*t)*c=0 := by
  have ht : t ≠ 0 := by
    intro he
    rw [he, zero_mul] at hs
    norm_num at hs
  subst E
  have hl : 2*m'+6*t*c=3*n := by linarith
  have hx : x=3*n*S-3*t*c+d-2-9*n := by linarith
  apply mul_left_cancel₀ ht
  rw [mul_zero]
  linear_combination hl-hr-t*hx-3*n*hs

theorem zeroScale (x y d E S t u m z : ℝ)
    (hx : x=y+4*E) (hm : m=E*S+t*(x/2+d*u+2-t))
    (he : 4*m=5*x+4*d-4*E+4-3*z) :
    d*(1-t*u)=E*(S-4+2*t)-(5-2*t)*y/4+2*t-1-t^2+3*z/4 := by
  subst x
  linear_combination hm-he/4

theorem equalTrace (L d m M E a h : ℝ)
    (ht : (L+2)^2-2*(L+1)*m=M+d*(M+3-2*a))
    (hc : 3*M=4-d+4*E-2*m)
    (hh : 2*M=4*E-L-d-h) :
    (L-d)*(M-1-h)=(4-2*a+h)*d+h := by
  have hm : 2*m=4+L-M+h := by linarith
  linear_combination ht + (L+1)*hm

theorem equalSize (S t x d M E m h u : ℝ)
    (hh : 2*M=4*E-x-2*d-h) (hc : 2*m=4+d+x-M+h)
    (hm : 2*m=2*E*S+t*(x+4-2*t+2*d*u)) :
    d*(S-1+2*t*u)= -(S+1)*M-(S/2-1+t)*x+(1-S/2)*h+(2-t)^2+t^2 := by
  linear_combination hc - hm + S/2*hh

theorem tieBound (mu H W p q S i r : ℝ)
    (hu : 0 ≤ mu) (hv : mu ≤ 2) (hh : H ≤ S) (hs : 0 ≤ S)
    (hp : 0 ≤ p) (hi : i ≤ 1) (hr : 0 ≤ r)
    (hq : q ≤ 3*H-2*S+7)
    (he : r=q-(3-mu)*(H+W)-mu*p+4+2*i) :
    W ≤ 13 := by
  by_contra! h
  nlinarith [mul_nonneg hu hp, mul_le_mul_of_nonneg_left hh hu,
    mul_le_mul_of_nonneg_right hv hs, mul_le_mul_of_nonneg_right hv (show 0 ≤ W by linarith)]

theorem tieScale (L d a W M S N E m t rho k : ℝ)
    (hh : (L-d)*(M-1-(W-2*M))=(4-2*a+(W-2*M))*d+(W-2*M))
    (hw : W=4*E-L-d)
    (hn : M=N*S+k)
    (hc : 3*M=4-d+4*E-2*m)
    (hm : 2*m=2*E*S+t*(L+d+4-2*d*rho-2*t)) :
    (3*L-d+2)*M=(L+1)*W+L+(3-2*a)*d ∧
    (3*N+2*E)*S=4-d+4*E-3*k-t*(4*E-W+4-2*d*rho-2*t) := by
  constructor
  · linear_combination hh
  · linear_combination hc - 3*hn - hm - t*hw

theorem lastTrace (d L M m E N b q i p r a h : ℝ)
    (ht : r=M+2*L+6-2*i+3*b+3*p-10*(q+1-i)-2*a)
    (hb : d*b=L*m-2*E+2*M)
    (hn : d*q=L*E+2*N)
    (hs : d*(2*r-L+4*(q+1-i)-2*p)=L^2+6*L+12-4*m)
    (hc : 3*M=3*L/2-d/2+9+4*E-3*m)
    (hh : 4*E=L+d-2*M-h) :
    (6*M-6*h-37)*L=(6*M-12*a+36*i-19+12*p)*d+34*M-96*N+5*h := by
  linear_combination 6*d*ht - 3*hs + 18*hb - 48*hn + (6*L+4)*hc - (6*L+5)*hh

theorem lastScale (d L M E m t S h u : ℝ)
    (hc : 3*M=3*L/2-d/2+9+4*E-3*m)
    (hm : 2*m=2*E*S+t*(L+d+6-2*d*u-2*t))
    (hh : 4*E=L+d-2*M-h) :
    (2-3*t*u)*d=(10-3*S)*E+3*h/2+9-3*t*(L+d+6-2*t)/2 := by
  linear_combination hc - 3*hm/2 - 3*hh/2

theorem lastLift (N E M m v S k : ℝ)
    (hn : M=N*S+k) (hm : m=E*S+v) :
    4*(E^2+N*v-E*k)=4*E^2+2*(N*(2*m)-2*E*M) := by
  linear_combination 4*E*hn - 4*N*hm

theorem oneJoint (x d q E N M m i p s b a W : ℝ)
    (ht : 4*s=M-2*(x+d)+2*b+2*p-4*(q+1-i)-2*a)
    (hb : d*b=(x+d)*m-2*E+2*M)
    (hn : d*q=(x+d)*E+2*N)
    (hs : d*(2*s+x+d+2+4*(q+1-i)-2*p)=(x+d)^2+4*(x+d)+8-4*m)
    (hc : 3*M=4-2*d+4*E-2*m)
    (hw : W=4*E-x-2*d) :
    (M+2*(M-W)+1)*x+2*d*(M-W+a+2*i+p-1)+8*M-8*N-3*W=0 := by
  linear_combination d*ht-2*hs+2*hb+4*hn+(x+d+4)*hc-(2*x+2*d+3)*hw

theorem oneSecondary (x d q E N M m i p s : ℝ)
    (hn : d*q=(x+d)*E+2*N)
    (hs : d*(2*s+x+d+2+4*(q+1-i)-2*p)=(x+d)^2+4*(x+d)+8-4*m)
    (hc : 3*M=4-2*d+4*E-2*m) :
    2*d*(s-p)=(x-4*E)*(x+d)+6*M-8*N+(4*i+2)*d+4*x-8*E := by
  linear_combination hs-4*hn-2*hc

theorem oneDivisor (f N M d c v h : ℝ)
    (hu : f^2+2*N*(4-2*d+2*f-3*M)-2*f*M=0)
    (hv : (3*N+f)*c+4*v*h^3*(2*N*(4+2*f)+f^2)=0) :
    (3*N+f)*(c+8*M*v*h^3) = -16*d*N*v*h^3 := by
  linear_combination hv-4*v*h^3*hu

theorem centralJoint (x d T l q E N M m i p s b a w : ℝ)
    (ht : T*s=M-l*(x+d+2)+(4-2*T)*i+T*b+T*p
      +(-2*T-4+2*l)*(q+1-i)+6-T+(2-T)*l-2*a)
    (hb : d*b=(x+d)*m-2*E+2*M)
    (hn : d*q=(x+d)*E+2*N)
    (hs : d*(2*s+x+d+2+4*(q+1-i)-2*p)=(x+d)^2+2*T*(x+d)+8*T-12+4*l-4*m)
    (hc : 3*M=(T-x-d)*l+T*(x/2+d+T-1-m)+3*(T-2)-T*d+4*E)
    (hw : 2*E=x+2*d+w) :
    (3*M-T*l-2*T-w*l+2*l+2)*x+d*(2*M+2*T*i+2*a-w*l+2*i*l-8*i-4)
      -2*M*T+6*M-4*N*l+8*N+2*T^2+T*w-10*T-4*w+12=0 := by
  linear_combination d*ht-T*hs/2+T*hb+(2*l-4)*hn+(x+d+2)*hc+(l*(x+d)+4-T)*hw

theorem centralScale (T l x d S t u m E w M : ℝ)
    (hm : m=E*S+t*(x/2+d*(1-u)+T-t))
    (hc : 3*M=(T-x-d)*l+T*(x/2+d+T-1-m)+3*(T-2)-T*d+4*E)
    (hw : 2*E=x+2*d+w) :
    (T*S+l-4+T*t*(1-u))*d = -3*M-(T*S-4)*w/2
      -((T*S-T+2*l+T*t)/2-2)*x+T*l+T*(T-1)+3*(T-2)-T*t*(T-t) := by
  linear_combination hc-T*hm-(T*S-4)*hw/2

theorem tieRounding (d g q N b m M S k h w : ℝ)
    (hn : d*q=(d+2*g+w)*g+2*N)
    (hb : d*b=-(d+2*g+w)*m+2*g+2*M)
    (hm : m= -g*S+h) (hM : M=N*S+k) :
    d*(q-g-g*b-q*m)=g*(w-2*k)+2*N*(1-h) := by
  linear_combination (1-m)*hn - g*hb - 2*N*hm - 2*g*hM

theorem tieSecondary (d g Y N T l q m i w p r H p1 : ℝ)
    (hn : d*q=Y*g+2*N) (hw : Y=d+2*g+w)
    (hs : d*(2*r+Y+2*(q+1-i)-2*p)=Y^2-2*T*Y+8*T-12+4*l-4*m)
    (hr : 2*r=2*p+H-p1+w/2-T+1+2*i) :
    d*(H-p1)=(w-2*T)*Y-w*d/2-4*N-4*m+8*T-12+4*l+(T-3)*d := by
  linear_combination hs - d*hr - 2*hn + Y*hw

theorem tieNorm (Y D E N T q : ℤ)
    (hn : q*D=Y*E-2*N) :
    (E-3*q)*D=((D-3*Y)-2*T)*E+2*(3*N+T*E) := by
  linear_combination -3*hn

theorem tieDividend (Y D E T C f k u : ℤ)
    (hf : f=D-3*Y) (hu : u*D=(f-2*T)*E+2*k)
    (hd : D ∣ 3*Y^3-4*T*Y^2+4*C*Y-8*E) :
    D ∣ (f-2*T)*f*(f^2+4*T*f+12*C)-144*k := by
  obtain ⟨r, hr⟩ := hd
  refine ⟨(f-2*T)*(f^2-3*Y*f+9*Y^2+4*T*(f-3*Y)+12*C-9*r)-72*u, ?_⟩
  linear_combination (f-2*T)*(f^2-3*Y*f+9*Y^2+4*T*(f-3*Y)+12*C)*hf
    -9*(f-2*T)*hr + 72*hu

theorem separate2 (L d l q E N M m i p s b a w : ℝ)
    (ht : 4*s=M+(-1-l)*(L+2)+(2-2)*i+2*b+2*p
      +(-10+2*l)*(q+1-i)+4+(2-2)*l-2*a)
    (hb : d*b=L*m-2*E+2*M)
    (hn : d*q=L*E+2*N)
    (hs : d*(2*s+L+2+4*(q+1-i)-2*p)=L^2+2*2*L+4+4*l-4*m)
    (hc : 3*M=(2-L)*l+2*((L+d)/2+1-m)+0-3*d+4*E)
    (hw : 2*E=L+d+w) :
    (3*L-d+8)*M= -((2*l-4)-(l+1)*w)*L-(2*a+(2*l-2)*i+2*p-2)*d
      +(4*l-4)*N+6*w := by
  linear_combination d*ht-4*hs/2+2*hb+(-2+2*l)*hn+(L+8/2)*hc+((l+1)*L+6)*hw

theorem separate3 (L d l q E N M m i p s b a w : ℝ)
    (ht : 1*s=M+(1-l)*(L+2)+(1-3)*i+3*b+3*p
      +(-8+2*l)*(q+1-i)+3+(1-2)*l-2*a)
    (hb : d*b=L*m-2*E+2*M)
    (hn : d*q=L*E+2*N)
    (hs : d*(2*s+L+2+4*(q+1-i)-2*p)=L^2+2*3*L+12+4*l-4*m)
    (hc : 3*M=(3-L)*l+3*((L+d)/2+2-m)+3-2*d+4*E)
    (hw : 2*E=L+d+w) :
    (3*L-d-4)*M= -((1-l)*w-(16+7*l)/3)*L-(2*a+(2*l-4)*i-2*p+2+l)*d
      +(4*l-12)*N-5*w/3 := by
  linear_combination d*ht-1*hs/2+3*hb+(-6+2*l)*hn+(L+2/3)*hc+((l-1)*L-5/3)*hw

def disc4 (a b c d : ℤ) : ℤ :=
  256*d^3-192*a*c*d^2-128*b^2*d^2+144*b*c^2*d-27*c^4
  +144*a^2*b*d^2-6*a^2*c^2*d-80*a*b^2*c*d+18*a*b*c^3+16*b^4*d
  -4*b^3*c^2-27*a^4*d^2+18*a^3*b*c*d-4*a^3*c^3-4*a^2*b^3*d+a^2*b^2*c^2

theorem discSquare (a b c d k : ℤ) (hc : k ∣ c) (hd : k^2 ∣ d) :
    k^2 ∣ disc4 a b c d := by
  obtain ⟨u, rfl⟩ := hc
  obtain ⟨v, rfl⟩ := hd
  refine ⟨256*k^4*v^3-192*a*k^3*u*v^2-128*b^2*k^2*v^2+144*b*k^2*u^2*v-27*k^2*u^4
    +144*a^2*b*k^2*v^2-6*a^2*k^2*u^2*v-80*a*b^2*k*u*v+18*a*b*k*u^3+16*b^4*v
    -4*b^3*u^2-27*a^4*k^2*v^2+18*a^3*b*k*u*v-4*a^3*k*u^3-4*a^2*b^3*v+a^2*b^2*u^2, ?_⟩
  unfold disc4
  ring

theorem disc321 (L M N d : ℤ)
    (hc : d ∣ 4*L^3+18*L^2+32*L+8*M)
    (hd : d^2 ∣ L^4+6*L^3+16*L^2+8*M*L+16*N) :
    d^2 ∣ -4096*(27*M^4-108*M^3-522*M^2*N+112*M^2+576*M*N^2+1896*M*N
                -256*N^3-949*N^2-1792*N) := by
  convert discSquare (4*L+6) (6*L^2+18*L+16) _ _ d hc hd using 1
  unfold disc4
  ring

theorem activeShift (I p1 H p T R A U W M j0 j1 r1 r i1 i c E w : ℝ)
    (hi : I=i1-2*i) (hu : U=A-R-W)
    (hr : r1-2*r=p1-H-2*p-E+I+c)
    (hc : c-E=T-1-w/2)
    (hj : j1-2*j0=R*I+U*(r1-2*r)+W*(p1-H-2*p)+(2-R)*W+T-2-M) :
    M+U*w/2=(R+U)*(i1-2*i)+(A-R)*(p1-H-2*p)+U*(T-1)+(2-R)*W+T-2-j1+2*j0 := by
  linear_combination hj+U*hr+U*hc+(R+U)*hi+(p1-H-2*p)*hu

theorem activeSecondary (T l q L d E N w r p i m : ℝ)
    (hs : d*(2*r-L+2*(q+1-i)-2*p)=L^2+2*T*L+8*T-12+4*l-4*m)
    (hn : d*q=L*E+2*N) (hw : 2*E=L+d+w) :
    2*d*r=2*(p+i-1)*d-(w-2*T)*L-4*N-4*m+8*T-12+4*l := by
  linear_combination hs-2*hn-L*hw

theorem active320 (L d N M w r p i m a : ℝ)
    (hr : 2*d*r=2*(p+i-1)*d-(w-6)*L-4*N-4*m+12)
    (hj : (3*L-d-4)*M= -(w-16/3)*L-(2*a-4*i-2*p+2)*d-12*N-5*w/3) :
    2*d*r=(3*L-d-4)*M+2*L/3+(2*a-2*i)*d+8*N+5*w/3-4*m+12 := by
  linear_combination hr-hj

theorem tailJoint (L d l M N w i p a : ℝ)
    (hj : (3*L-d+8)*M= -((2*l-4)-(l+1)*w)*L-(2*a+(2*l-2)*i+2*p-2)*d
      +(4*l-4)*N+6*w) :
    let h := M-(l+1)*w/2
    let r := a+(l-1)*i+p-1
    (M+2*h+2*l-4)*(L-d)+(2*h+2*l-4+2*r)*d+8*M-(4*l-4)*N-6*w=0 := by
  dsimp
  linear_combination hj

theorem tailSquare (x m M N C d : ℤ)
    (hs : d ∣ x^2+4*x+4*C-4*m)
    (hf : d^2 ∣ x^4+4*x^3+4*C*x^2+8*M*x+16*N) :
    d^2 ∣ x^2*(8*(m-C*d)-4*x-4*C)+8*M*x+16*N-16*(m-C*d-x-C)^2 := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨v, hv⟩ := hf
  refine ⟨v-(k+4*C)^2, ?_⟩
  have hh : x^2-4*(m-C*d-x-C)=d*(k+4*C) := by linear_combination hk
  linear_combination hv-(x^2-4*(m-C*d-x-C)+d*(k+4*C))*hh

theorem tailTransfer (n M d J j x : ℤ)
    (hm : (n+2)*M=d*J-2*(n-1)^2+4*n*(n-1)-4*n*d-2*n*x+8*n)
    (hj : j*d=(n-1)*x-2*n) :
    n+2 ∣ (4*j-3*(J+8))*x+4*(J+8)-10*j := by
  refine ⟨j*(M-2*n-4+4*d+2*x)-(J+8)*(x-2), ?_⟩
  linear_combination -j*hm-(J+8)*hj

theorem tinyRound (L d E M m t k S rho : ℝ)
    (hc : 2*m= -L-2*d+4*E+6-3*M) (ha : m+M=E/2)
    (hM : M= -E*S+k) (hm : m=E*S+t*(2-t+(L+d)/2-d*rho))
    (hk : k=t*(3-t*(2-t))) (ht : S*t=1) :
    t*(3-t*(2-t)+5-t-k/2-d/2+3*E/2-d*rho)=0 := by
  linear_combination (1+t)*ha-t/2*hc-hm-(1-t/2)*hM-hk-E/2*ht

theorem tinyParity (L c d E M m q b : ℤ)
    (hc : 2*m= -L-2*d+4*E+6-3*M) (ha : 2*(m+M)=E)
    (hl : 2*c=L+d+2) (he : 4 ∣ E) (hd : 2 ∣ d) :
    -E*b+q*m ≠ 1 := by
  obtain ⟨u, hu⟩ := he
  obtain ⟨v, hv⟩ := hd
  have hm : 2 ∣ m := by omega
  obtain ⟨w, hw⟩ := hm
  rw [hu, hw]
  intro hx
  have h : 2*(-2*u*b+q*w)=1 := by linear_combination hx
  omega

end Letac.Opposite

#print axioms Letac.Opposite.first
#print axioms Letac.Opposite.change
#print axioms Letac.Opposite.subtract
#print axioms Letac.Opposite.multiplication
#print axioms Letac.Opposite.correctY
#print axioms Letac.Opposite.square
#print axioms Letac.Opposite.cubic
#print axioms Letac.Opposite.firstTrace
#print axioms Letac.Opposite.scaledCubic
#print axioms Letac.Opposite.bound
#print axioms Letac.Opposite.fourth
#print axioms Letac.Opposite.fourthDivisor
#print axioms Letac.Opposite.removeM
#print axioms Letac.Opposite.transfer
#print axioms Letac.Opposite.transferSquare
#print axioms Letac.Opposite.singular
#print axioms Letac.Opposite.eliminateLimit
#print axioms Letac.Opposite.normPair
#print axioms Letac.Opposite.diagonalInteger
#print axioms Letac.Opposite.translatedSquare
#print axioms Letac.Opposite.finalLimit
#print axioms Letac.Opposite.auxiliaryExpansion
#print axioms Letac.Opposite.auxiliaryBound
#print axioms Letac.Opposite.auxiliaryLimit
#print axioms Letac.Opposite.smallCubic
#print axioms Letac.Opposite.smallNegative
#print axioms Letac.Opposite.smallChange
#print axioms Letac.Opposite.negativeElimination
#print axioms Letac.Opposite.positiveElimination
#print axioms Letac.Opposite.positiveJoint
#print axioms Letac.Opposite.positiveRounding
#print axioms Letac.Opposite.activeComparison
#print axioms Letac.Opposite.zeroLift
#print axioms Letac.Opposite.zeroScale
#print axioms Letac.Opposite.equalTrace
#print axioms Letac.Opposite.equalSize
#print axioms Letac.Opposite.tieBound
#print axioms Letac.Opposite.tieScale
#print axioms Letac.Opposite.lastTrace
#print axioms Letac.Opposite.lastScale
#print axioms Letac.Opposite.lastLift
#print axioms Letac.Opposite.oneJoint
#print axioms Letac.Opposite.oneSecondary
#print axioms Letac.Opposite.oneDivisor
#print axioms Letac.Opposite.centralJoint
#print axioms Letac.Opposite.centralScale
#print axioms Letac.Opposite.tieRounding
#print axioms Letac.Opposite.tieSecondary
#print axioms Letac.Opposite.tieNorm
#print axioms Letac.Opposite.tieDividend
#print axioms Letac.Opposite.separate2
#print axioms Letac.Opposite.separate3
#print axioms Letac.Opposite.discSquare
#print axioms Letac.Opposite.disc321
#print axioms Letac.Opposite.activeShift
#print axioms Letac.Opposite.activeSecondary
#print axioms Letac.Opposite.active320
#print axioms Letac.Opposite.tailJoint
#print axioms Letac.Opposite.tailSquare
#print axioms Letac.Opposite.tailTransfer
#print axioms Letac.Opposite.tinyRound
#print axioms Letac.Opposite.tinyParity
