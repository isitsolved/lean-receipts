import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Letac.FourthRow
set_option maxHeartbeats 1500000

theorem extraSplit (a u v w i j k e : ℝ) :
    i*(a*v)+j*((1-a)*u)+k*(a*w) =
    i*(a*v+(1-a)*u)+k*(a*w+e*(1-a)*u)+(j-i-e*k)*((1-a)*u) := by ring

theorem offsets (L d e I t t₁ : ℤ)
    (ht : t=L+1) (ht₁ : t₁=(1+e)*t-(2-e)*d) :
    -t+1= -L ∧ -t₁-t+e-I= -(2+e)*L+(2-e)*d-(I+2) := by
  subst t t₁
  constructor <;> ring

theorem fourthMass (a u L : ℝ) :
    u*(a^2-u)-L*((1-a)*u)=(a^2+L*a-L)*u-u^2 := by ring

theorem shiftedMass (a u L d e U : ℝ) :
    e*(u*(a^2-u))+u*(1-U*a+2*a^2-e*u)+
      (-(2+e)*L+(2-e)*d-U)*((1-a)*u) =
    2*e*(u*(a^2-u)-L*((1-a)*u))+(2-e)*(a^2+(L-d)*a)*u+
      (1-(2-e)*L+(2-e)*d-U)*u := by ring

theorem quarticSplit (z s T m₂ η₂ p l r W N M d : ℝ)
    (hw : 4*(T-1-W)=2*m₂-s*(2*T+s)+d*p)
    (hm : -8*M=4*η₂+2*s*m₂+d*l) (hn : 16*N=4*s*η₂+d*r) :
    z^4-2*T*z^3+4*(T-1-W)*z^2-8*M*z+16*N=
      (z+s)*(z^3-(2*T+s)*z^2+2*m₂*z+4*η₂)+d*(p*z^2+l*z+r) := by
  linear_combination z^2*hw+z*hm+hn

theorem pairAction (z s V g R d : ℝ) (hd : d≠0)
    (hf : (z+s)*g+d*R=0) (hg : g= -d*V) : (z+s)*V=R := by
  apply mul_left_cancel₀ hd
  linear_combination (z+s)*hg-hf

theorem dividedDifferences (z s T m₂ η₂ p l r : ℝ) :
    (z^3-(2*T+s)*z^2+2*m₂*z+4*η₂)-
      ((-s)^3-(2*T+s)*s^2-2*m₂*s+4*η₂)=
     (z+s)*(z^2-(2*T+2*s)*z+2*m₂+s*(2*T+2*s)) ∧
     p*z^2+l*z+r-(p*s^2-l*s+r)=(z+s)*(p*(z-s)+l) := by
  constructor <;> ring

theorem squareReduction (z s V Q P R R₀ g₀ d p l : ℝ)
    (hg : d*V+g₀+(z+s)*Q=0)
    (hr : (z+s)*V=R)
    (hp : R-R₀=(z+s)*P)
    (he : P=p*(z-s)+l) :
    d*V^2= -R₀*Q+g₀*P+d*p*R+(d*(l-2*p*s)-g₀)*V := by
  subst P
  linear_combination (V-(p*(z-s)+l))*hg+(d*p-Q)*hr-Q*hp

theorem fourthDivisor (s d X L T p l R₀ : ℤ)
    (hs : s=L+d)
    (hy : 16*d*X=2*d*(l+(2*T+s)*p-s*p)+4*L*d*p-(d*p^2-R₀)) :
    d ∣ R₀ ∧ R₀=d*(16*X-4*p*(T+L)-2*l+p^2) := by
  subst s
  have H : R₀=d*(16*X-4*p*(T+L)-2*l+p^2) := by linear_combination -hy
  exact ⟨⟨_,H⟩,H⟩

theorem orderFactor (s V Q P R ρ Γ d p l : ℝ)
    (hd : d≠0)
    (he : d*V^2= -(d*ρ)*Q+d*Γ*P+d*p*R+(d*(l-2*p*s)-d*Γ)*V) :
    V^2= -ρ*Q+Γ*P+p*R+(l-2*p*s-Γ)*V := by
  apply mul_left_cancel₀ hd
  linear_combination he

theorem switchedTrace (T I h W B a a' p p' r r' j j' z z' : ℤ)
    (hw : T*(1-(I+2))+h*(T+W)=T-B)
    (hz : z'-z=j-j')
    (hi : a'+p'-(a+p)=(I+2)*(z'-z)+j'-j)
    (hr : r'-p'-(r-p)= -h*(z'-z)) :
    T*(a'-a)+(T+W)*(r'-r)-W*(p'-p)=(T-B)*(j'-j) := by
  linear_combination T*hi+(T+W)*hr+(T*(I+2)-h*(T+W))*hz+(j'-j)*hw

theorem traceDifference (e h T B I W L d c H m M dz dj di dp dr G : ℝ)
    (hk : h=2-e) (hw : h*W=I*T+e*T-B)
    (hc : 2*c=L+d+2*(T-1))
    (hm : 3*M=(L-T)*W+T*(c-m)-4*H/h-T*d)
    (hdiv : h*(4*H/h)=4*H)
    (hz : dz=H-e-dj)
    (hi : di+dp=(I+2)*dz+dj+h*m-1)
    (hr : dr=dp-h*dz+e+h*(d-c)+I)
    (hg : G=T*di+(T+W)*dr-W*(dp+I+e)+h*((T-1)*W+M)) :
    2*G=2*((B-4)*H-(B-T)*e+T*(I-1)-(B-T)*dj)+h*(W*(L+d-2*T)-4*M) := by
  linear_combination 2*hg+2*T*hi+2*(T+W)*hr+2*h*hm-2*hdiv-
    2*dz*hw+2*B*hz-2*T*dz*hk-h*W*hc

theorem matchingTrace (J J₀ J₁ T B k j j' j₁ E : ℤ)
    (hs : J=J₀+(T-B)*(j'-j))
    (ht : 2*(J₁-k*J)=2*(E-(B-T)*(j₁-k*j'))) :
    J₁=k*J₀+(B-T)*(k*j-j₁)+E := by
  have H : J₁-k*J=E-(B-T)*(j₁-k*j') := by omega
  linear_combination H+k*hs

theorem traceWindow (J₀ J₁ j j₁ E : ℤ)
    (h0 : -1≤J₀) (h0' : J₀≤5) (h1 : -3≤J₁) (h1' : J₁≤5)
    (hj : 0≤j) (hj' : j≤1) (hk : 0≤j₁) (hk' : j₁≤1)
    (he : J₁=2*J₀+2*j-j₁+E) :
    -15≤E ∧ E≤8 := by omega

theorem negativeFamily (I c N M H : ℤ) (hi : 1≤I)
    (hm : M≤(I+1)*N-1) (hc : 2*N≤c) (hh : H+2*N≤-4)
    (hb : (I-1)*c-1-2*H-2*M≤8) : False := by
  linarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hc)]

theorem positiveFamily (I c N M H : ℤ) (hi : 1≤I)
    (hm : (I+1)*N-1≤M) (hc : c≤2*N) (hh : 9≤H+2*N)
    (hb : -15≤(I-1)*c-1-2*H-2*M) : False := by
  linarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hc)]

theorem cubicClosure (a u L Y Z : ℝ)
    (hy : u^2=(a^2+L*a-L)*u-Y)
    (hz : a^3=2*a*u+Z) :
    a^3*u= -2*L*(a^2-a)*u+2*a*Y-Z*u := by
  linear_combination -u*hz-2*a*hy

theorem smallNormBounds (N M I : ℤ) (S κ : ℝ)
    (hs : (I:ℝ)+1<S) (hk : -2<κ) (hk' : κ<0)
    (hm : (M:ℝ)=N*S+κ) :
    (N<0 → M≤(I+1)*N-1) ∧ (0<N → (I+1)*N-1≤M) := by
  constructor
  · intro hn
    have H := mul_lt_mul_of_neg_right hs (show (N:ℝ)<0 by exact_mod_cast hn)
    have h : M<(I+1)*N := by
      exact_mod_cast (show (M:ℝ)<(I+1 : ℝ)*N by linarith)
    omega
  · intro hn
    have H := mul_lt_mul_of_pos_right hs (show (0:ℝ)<N by exact_mod_cast hn)
    have h : (I+1)*N-2<M := by
      exact_mod_cast (show ((I:ℝ)+1)*N-2<(M:ℝ) by linarith)
    omega

end Letac.FourthRow
#print axioms Letac.FourthRow.extraSplit
#print axioms Letac.FourthRow.offsets
#print axioms Letac.FourthRow.fourthMass
#print axioms Letac.FourthRow.shiftedMass
#print axioms Letac.FourthRow.quarticSplit
#print axioms Letac.FourthRow.pairAction
#print axioms Letac.FourthRow.dividedDifferences
#print axioms Letac.FourthRow.squareReduction
#print axioms Letac.FourthRow.fourthDivisor
#print axioms Letac.FourthRow.orderFactor
#print axioms Letac.FourthRow.switchedTrace
#print axioms Letac.FourthRow.traceDifference
#print axioms Letac.FourthRow.matchingTrace
#print axioms Letac.FourthRow.traceWindow
#print axioms Letac.FourthRow.negativeFamily
#print axioms Letac.FourthRow.positiveFamily
#print axioms Letac.FourthRow.cubicClosure
#print axioms Letac.FourthRow.smallNormBounds
