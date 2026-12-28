import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Letac.Projection
set_option maxHeartbeats 1500000

theorem normProjection (D d R G h N : ℤ)
    (hn : 2*h*N = (D-d)*(d+R)+(G+d+R-D)*d) :
    d*G=2*h*N-D*R := by linear_combination -hn

theorem singular (D d R h N T : ℤ) (hD : D ≠ 0)
    (hn : d*0=2*h*N-D*R) (hz : 4*h*N=T*D) :
    2*R=T := by
  apply mul_left_cancel₀ hD
  linear_combination 2*hn + hz

-- b is h(m+U eta), C is C', g is g_*.
theorem centeredTrace (M W A T h D d R g b C : ℝ)
    (h₁ : 2*h*M=h*(W+T-A)*(D/2+T-1)-h*W*(2*T-1)+g*(d+R)+C)
    (h₂ : h*M=h*(W+A)*(D/2+T-1+R)-h*(T-1)*W-T*b-C) :
    (2*h*(W+A)-g)*(D+4*R)=
    (-2*h*(2*A-T)-g)*D-4*h*(W+3*A-T)*(T-1)-4*h*W+4*g*d+8*T*b+12*C := by
  linear_combination 4*h₁-8*h₂

theorem rowBase (d D T W m p r z h Q : ℝ) (hd : d≠0)
    (hr : 2*d*r=(D-d)*D-2*d*(D-d+h*z)+2*T*(D-d)+4*(T-1)-4*(W+m)+2*d*(p-1))
    (hq : 2*d*(Q+3*D/2+T+1)=D^2+2*T*D+4*(T-1)-4*(W+m)) :
    r-p=Q+d-h*z := by
  apply mul_left_cancel₀ (show 2*d≠0 by exact mul_ne_zero (by norm_num : (2:ℝ)≠0) hd)
  linear_combination hr-hq

theorem rowTrace (h W T A M D d z Q E J B : ℝ)
    (hr : M=E+(2*A-T)*(Q+d-h*z)+(A-T)*(D-d+1)+J+B*z-(T+D-d+h*z)*W) :
    (h*(2*A-T+W)-B)*z =
      E+(2*A-T)*Q+(A-T)*(D+1)+J-(T+D)*W-M+(A+W)*d := by
  linear_combination hr

-- l is 1-j, B is B_*, E is Ti+Kp, J is C_j.
theorem jointTrace (h W T A M D d R z Q E J B l G C g c K : ℝ)
    (hn : h*z=G+d+R-D+h*l)
    (hr : (h*(K+W)-B)*z =
      E+K*Q+(A-T)*(D+1)+J-(T+D)*W-M+(A+W)*d)
    (ha : 4*h*M=h*W*(D-2*T)+2*(C+g*(d+R)-(A-T)*h*c))
    (hk : K=2*A-T) :
    (h*(K+W)-B)*G =
      h*(E+K*(Q+D-R-h*l)+(A-T)*(D+1)+J-W*(T/2+(D+4*R)/4+h*l))
      +B*(R-D+h*l)-(C+g*R-(A-T)*h*c)/2+(-h*(A-T)+B-g/2)*d := by
  subst K
  linear_combination h*hr-(h*(2*A-T+W)-B)*hn-ha/4

theorem scaledStrip (S U T h W M N b H L A c d m u σ κ : ℝ)
    (hw : h*W=T*U-b) (hm : h*m=h*u-H*S)
    (hM : M=N*S+κ) (hs : S=U+σ)
    (ht : 3*h*M=(L-T)*(h*W)+h*T*c-T*(h*m)-4*H-h*A*d) :
    (T*(L+H-T)-3*h*N)*S =
      b*(L-T)+T*(L-T)*σ-h*T*c+4*H+h*A*d+3*h*κ+T*h*u := by
  rw [hw,hm,hM] at ht
  linear_combination -ht+T*(L-T)*hs

theorem affineStrip (U T h W M N b H L A c d m u σ j : ℝ)
    (hw : h*W=T*U-b) (hm : h*m=h*u-H*(U+σ))
    (hM : M=N*U+j)
    (ht : 3*h*M=(L-T)*(h*W)+h*T*c-T*(h*m)-4*H-h*A*d) :
    (T*(L+H-T)-3*h*N)*U =
      T*h*u-T*H*σ+3*h*j+b*(L-T)-h*T*c+4*H+h*A*d := by
  rw [hw,hm,hM] at ht
  linear_combination -ht

theorem deltaNorm (h M N a W T D C g H A c δ κ : ℝ)
    (hM : a*M=N+a*κ) (hd : δ=h*W*a-T)
    (ha : 4*h*M=h*W*(D-2*T)+2*(C+g*H-(A-T)*h*c)) :
    4*h*N-T*D=δ*(D-2*T)-2*T^2+2*a*(C+g*H-(A-T)*h*c)-4*h*a*κ := by
  subst δ
  linear_combination a*ha-4*h*hM

theorem smallNegative (q q₁ M : ℤ) (hq : 97 ≤ max q q₁) (hH : q₁ ≤ 2*q)
    (hlo : -51 ≤ 2*M) (hhi : M ≤ 42-2*q) : False := by omega

theorem smallPositive (N M : ℤ) (hn : 100 ≤ N) (hm : 2*N-2 ≤ M)
    (hu : 2*M ≤ 59) : False := by omega

-- The a^2 coefficient after eliminating a^4 and d*u.
theorem yCorrection (d y W m T L c : ℝ)
    (hc : 2*c=L+d+2*(T-1))
    (h₂ : -2*m+2*(-W+T-1) = -d*y-L*(1+c)) :
    2*(m+W)-(L+2)*c=d*(y-1) := by
  linear_combination -h₂-hc

theorem rowFromY (D d W m T p r z h y : ℝ)
    (hy : 2*(m+W)-(D-d+2)*(D/2+T-1)=d*(y-1))
    (hr : y=p-r-(D-d)-1-h*z) :
    2*d*r=(D-d)*D-2*d*(D-d+h*z)+2*T*(D-d)+4*(T-1)-4*(W+m)+2*d*(p-1) := by
  subst y
  linear_combination 2*hy

theorem finalFirst (y i p j J r z : ℤ)
    (hy : 2*(-29+1)-(-40+2)*(-19)=2*(y-1))
    (hi : 0 ≤ i) (_hp : 0 ≤ p) (hj : 0 ≤ j) (hj' : j ≤ 1) (hJ : -1 ≤ J)
    (hz : z=189-j) (hb : i+p=3*z+j-565) (hr : r=p-y+39-z)
    (ht : -25=i+3*r-39+5-3*j-2*J-3*z-(1-40+z)) : False := by omega

theorem finalSecond (y i p j J r z : ℤ)
    (hy : 2*(-96+10)-(-32+2)*(-14)=4*(y-1))
    (hi : 0 ≤ i) (_hp : 0 ≤ p) (hj : 0 ≤ j) (hj' : j ≤ 1) (hJ : -1 ≤ J)
    (hz : z=61-j) (hb : i+p=12*z+j-724) (hr : r=p-y+31-z)
    (ht : -96=i+3*r-31+5-3*j-2*J-3*z-10*(1-32+z)) : False := by omega

theorem finalThird (y i p j J r z : ℤ)
    (hy : 2*(-11+2)-(-15+2)*(-6)=y-1)
    (_hi : 0 ≤ i) (_hp : 0 ≤ p) (_hj : 0 ≤ j) (_hj' : j ≤ 1) (hJ : -1 ≤ J)
    (hz : z=49-j) (hb : i+p=3*z+j-145) (hr : r=p-y+14-z)
    (ht : -14=2*i+2*r+4-2*j-2*J-2*z-2*(2-15+z)) : False := by omega

end Letac.Projection
#print axioms Letac.Projection.normProjection
#print axioms Letac.Projection.singular
#print axioms Letac.Projection.centeredTrace
#print axioms Letac.Projection.rowBase
#print axioms Letac.Projection.rowTrace
#print axioms Letac.Projection.jointTrace
#print axioms Letac.Projection.scaledStrip
#print axioms Letac.Projection.affineStrip
#print axioms Letac.Projection.deltaNorm
#print axioms Letac.Projection.smallNegative
#print axioms Letac.Projection.smallPositive
#print axioms Letac.Projection.yCorrection
#print axioms Letac.Projection.rowFromY
#print axioms Letac.Projection.finalFirst
#print axioms Letac.Projection.finalSecond
#print axioms Letac.Projection.finalThird
