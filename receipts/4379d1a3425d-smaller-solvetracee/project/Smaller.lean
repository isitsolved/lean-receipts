import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Letac.Smaller
set_option maxHeartbeats 1800000

theorem traceG (L M T A W e r s z i p D au : ℝ)
    (hL : L=T*i+(A-W)*(r+1)+W*(p+1-T)+M-au)
    (ha : 2*au=T+(A-W)-(3*T-2)*W+3*M-
      (4-i*T-(i-D)*(4-T)-r*(A-W)-s*(4-A-W)-z*(4-4*W-e*(A-W))-p*2*W)) :
    M=(4-T)*D+(2*T-4)*i+A*(1+r+s)-4*(s+z)+4-T-2*L+
        (T-1+s-r)*W+(4*W+e*(A-W))*z := by
  linear_combination 2*hL-ha

theorem eliminateG0 (d n D D1 W T x th A : ℝ)
    (hd : 3*d*D=(n-1)*W+2*x+(5-3*n-2*T)*th+d*(2*A-3))
    (h1 : D1=2*(W-th)+D-1) :
    (6*d+n-1)*D=(n-1)*(1+D1)+4*x+2*(4-2*n-2*T)*th+2*d*(2*A-3) := by
  linear_combination 2*hd-(n-1)*h1

theorem endpointG1 (b B m C d r t W g : ℝ)
    (he : 2*B=(1+t)*C+(r-1)*d)
    (hb : B=b*((2-b)*W+g-(m-4*C)/3)) :
    (3*(1+t)-8*b)*C=2*b*(3*((2-b)*W+g)-m)-3*(r-1)*d := by
  linear_combination 6*hb-3*he

theorem eliminateG1 (d t M V T A D W C K y z : ℤ)
    (hm : 12*M=4*(5-t)*W-V*(y+z*d)-16*C+4*(4-A)*d)
    (hk : M=V*D+K)
    (hd : 12*d*D= -4*(1+t)*W+8*(C-d)+(5+3*t-2*T)*(y+z*d)+4*d*(2*A-3)) :
    (16*d+8*V)*C=(4*(4-A)-V*z)*d^2+
       (4*(5-t)*W-V*y-12*K-V*(4*(2*A-5)+(5+3*t-2*T)*z))*d+
       V*(4*(1+t)*W-(5+3*t-2*T)*y) := by
  linear_combination d*hm-12*d*hk-V*hd

theorem divisorG1 (d V C a b c : ℤ)
    (he : (16*d+8*V)*C=a*d^2+b*d+c) :
    2*d+V ∣ V^2*a-2*V*b+4*c := by
  refine ⟨32*C-(2*d-V)*a-2*b, ?_⟩
  linear_combination -4*he

theorem traceE (T A W L M r s z i j p D e I U au : ℝ)
    (hi : D=i-j-I*z) (hu : U=T*I+e*A+(2-e)*W)
    (hL : L=T*i+(A-W)*(r+1)+W*(p+1-T)+M-au)
    (ha : 2*au=T+(A-W)-(3*T-2)*W+3*M-
      (4-i*T-j*(4-T)-r*(A-W)-s*(4-A-W)-z*(4-4*W-T*I-e*(A-W))-p*2*W)) :
    M=T*D+(T-1+s+e*z-r)*W+(2*T-4)*j+A*(1+r+s-e*z)+4-T-4*(s+z)+2*U*z-2*L := by
  linear_combination 2*hL-ha-T*hi-2*z*hu

theorem solveTraceE (T A W d M X Y D l c K : ℤ)
    (hm : M=T*D+c*W+K)
    (hc : 12*M=4*l*W+T*Y-8*X-4*d*A) :
    4*(3*c-l)*W=T*Y-8*X-4*d*A-12*T*D-12*K := by
  linear_combination hc-12*hm

theorem eliminateE (T A W d X Y D l J K q N y z : ℤ)
    (hw : 4*J*W=T*Y-8*X-4*d*A-12*T*D-12*K)
    (hd : 12*d*D=4*l*W+4*X+(6-3*l-2*T)*Y+4*d*(2*A-3))
    (hn : l*X=2*d*q-4*N) (hy : Y=y+z*d) :
    12*l*(J*d+l*T)*D=
      (l*(T*l*z-16*q-4*l*A)+J*(8*q+(6-3*l-2*T)*l*z+4*l*(2*A-3)))*d+
      l*(T*l*y+32*N-12*l*K)+J*(-16*N+(6-3*l-2*T)*l*y) := by
  linear_combination l*J*hd+l^2*hw+(4*J-8*l)*hn+(T*l^2+J*l*(6-3*l-2*T))*hy

theorem divisorE (l J d T D U F : ℤ)
    (h : 12*l*(J*d+l*T)*D=U*d+F) :
    (J*d+l*T)*(12*l*J*D-U)=J*F-l*T*U := by
  linear_combination J*h

theorem scaledE (T D l W h u F k H a A b x : ℝ)
    (hw : F*W=F*h-3*T*x) (hd : 3*D=l*W*u+2*a*u^3+((6-2*T)*u-3*l)*H+b*(2*A-3)*u^2)
    (hx : x*u=D*k) :
    (3*F+3*T*l*k)*D=F*(l*h*u+2*a*u^3+((6-2*T)*u-3*l)*H+b*(2*A-3)*u^2) := by
  linear_combination F*hd+l*u*hw-3*T*l*hx


theorem collisionBound (n d X i s z H P t : ℝ)
    (hi : 0 ≤ i) (hz : 0 ≤ z) (ht : 2 ≤ t)
    (hm : i+s+z=3*X-2)
    (hp : P=s+2*z+3*(H-1-n+d))
    (hu : P ≤ 7-2*t+3*H-t*i) :
    3*(X+d)+2*t-12 ≤ 3*n := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) hi]

theorem fixedFourth (A T W i j z y L K : ℤ)
    (hA : 1 ≤ A ∧ A ≤ 2) (hT : 1 ≤ T ∧ T ≤ 2) (hw : W ≥ A+1)
    (hi : 0 ≤ i ∧ i ≤ 1) (hj : 0 ≤ j ∧ j ≤ 1)
    (hl : 1 ≤ L ∧ L ≤ 2) (hk : 1 ≤ K ∧ K ≤ 2)
    (he : L-K=(T-A)*(i-j)+(2*W-A)*(z-y)) : z=y := by
  have ha : -1 ≤ (T-A)*(i-j) ∧ (T-A)*(i-j) ≤ 1 := by
    rcases (show T-A = -1 ∨ T-A = 0 ∨ T-A = 1 by omega) with h|h|h <;> rw [h] <;> omega
  by_contra hn
  rcases (show 1 ≤ z-y ∨ 1 ≤ y-z by omega) with h|h
  · nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*W-A by omega)]
  · nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*W-A by omega)]

theorem jointG (n d X T A W L K i j z y B m D M t : ℤ)
    (hb : 4*B=(1-n)*X+2*d*m)
    (hm : M=(4-T)*D+(2*T-4)*i+A+(A-W)*n+(2*A-4)*(m-i-z)+(4*W-4)*z+4-T-2*L+(T-1)*W)
    (hd : 3*d*D=(n-1)*W+X+(5-3*n-2*T)*t+d*(2*A-3))
    (ht : (4-T)*t=(5+n)*W-2*X-d*A-3*M)
    (hk : 2*M=(n+d+3-2*y)*W-A*(X-1+2*d-y)-(T-A)*j+K) :
    3*((16-8*A)*B+(2*A*T-3*A-2*T)*X+
      (W-A)*((10-4*T-2*y-8*z)*d+6*n*y+(4*T-10)*y+1)+
      d*((A-T)*(4*i+j)-A*(y+4*z)-3*A+K+4*L)+
      3*n*((T-A)*j+A*(y-1)-K)+
      (5-2*T)*((A-T)*j-A*y+K)+(6-2*T)*A)
      =3*(n-d)*((n+d)*W-A*(X+2*d)) := by
  linear_combination 6*d*hm+2*(4-T)*hd+2*(5-3*n-2*T)*ht-
    3*(d+5-3*n-2*T)*hk-3*(2*A-4)*hb

theorem congruenceG (d n T A W z s M D X Y K : ℤ)
    (hm : M=(4-T)*D+(T-1-n+4*z)*W+(2*A-4)*s+K)
    (hd : 12*d*D=4*(n-1)*W+4*X+(5-3*n-2*T)*Y+4*d*(2*A-3))
    (ht : 12*M=4*((5+n)*W-2*X-d*A)-(4-T)*Y) :
    4*(d*(8+4*n-3*T-12*z)-(4-T)*(n-1))*W=
     (4-T)*(d+5-3*n-2*T)*Y+4*(4-T)*X+4*d*((4-T)*(2*A-3)+2*X+d*A+3*K)+12*d*(2*A-4)*s := by
  linear_combination 12*d*hm+(4-T)*hd-d*ht


theorem shiftedBalance (T A W i r i₁ r₁ m R n h z P P₁ G H D L L₁ M : ℤ)
    (hm : M=(4-T)*D+2*(T-A)*i+(A-W)*n+(2*A-4)*m+
       2*W*z+A+4-T-2*L+(T-1)*W)
    (hx : M=L₁-2*L-T*(i₁-2*i)-(A-W)*(r₁-2*r)+W*(2*P-P₁-G+H+T-1))
    (hr : R=i+r) (hn : n=R-m) (hh : h=i₁+r₁-R) :
    (4-T)*D=(4-A-W)*m-2*W*z-(A-W)*h+
      W*(2*P-P₁-G+H+2*i-i₁)+(A-T)*i₁+L₁-A-(4-T) := by
  linear_combination hx-hm-(A-W)*hn-2*(A-W)*hr+(A-W)*hh

theorem solveChanged (M d D A T W X n C J t : ℤ)
    (hc : M=(4-T)*D+C)
    (hd : 3*d*D=(n-1)*W+2*X+J*t+d*(2*A-3))
    (ht : (4-T)*t=(5+n)*W-4*X-d*A-3*M) :
    3*(d+J)*M=3*d*C+(4-T)*((n-1)*W+2*X+d*(2*A-3))+J*((5+n)*W-4*X-d*A) := by
  linear_combination 3*d*hc+(4-T)*hd+J*ht

theorem activeNorm (B d n X m R k h : ℤ)
    (hb : 2*B=(1-n)*X+d*m) (hx : X=1+k-m)
    (hd : d=h-k-n) (hn : n=R-m) :
    2*B=(1-R)*(1+k)+m*h := by
  linear_combination hb+(1-n)*hx+m*hd-(1+k)*hn


theorem jointE (X d M W T A j m B z L D θ η : ℝ)
    (hm : M=T*D+(T-(1+d-X))*W+2*(T-A)*j+(2*A-4)*m+
       (2*B-2*A)*z+A*(1+d-X)+4-T-2*L)
    (hd : 3*d*D=(1+d-X)*W+2*η+(6-3*(1+d-X)-2*T)*θ+d*(2*A-3))
    (ht : T*θ=3*M-(1+d-X)*W+4*η+d*A) :
    (4*d-3*X+2*T-3)*M+(T*X-2*T*d-T-X^2+X*d+d+1)*W+
      d*(2*(A-T)*j+(4-2*A)*m+(2*A-2*B)*z-2*A+2*L+2*T-4)+
      (2*T-4*X+4*d-4)*η=0 := by
  linear_combination d*hm+T/3*hd+((6-3*(1+d-X)-2*T)/3)*ht

theorem shiftedE (X d M W T A j k B z i θ I K : ℝ)
    (hk : K=T*i+(A-W)*(2*d+k-z-j)+W*(X-1+k+z-j)+2*M)
    (hi : i=2*(W-θ)-1+I+j+I*z)
    (ht : T*θ=3*M-(1+d-X)*W+2*k+d*A)
    (hb : B=T*I+2*W) :
    4*M=(2*T-1-X)*W-(4-A)*k+(B-A)*z-K-T+B+(T-A)*j := by
  linear_combination hk+T*hi-2*ht-(1+z)*hb


theorem betaElimination (d V M w T A j q B J L k H K : ℤ)
    (hj : (4*d+3*V+2*T-6)*M-((d+V-T)*d-(d+V-1)^2-T*(d+V-1)-T+1)*w+
      d*(2*(A-T)*j+(4-2*A)*(q+1)+(2*A-2*B)*(q+1-J)-2*A+2*L+2*T-4)+
      (T+2*(d+V-1)-2)*k=0)
    (hm : 4*M=-(V+2*T-2)*w-(4-B)*k+H)
    (hk : K=(d+V)*k-2*d*q)
    (ht : (T-1)*(T-2)=0) :
    (V-2*T+2)^2*w+(4*B-8)*K+((4-B)*V+2*B*T-6*B-4*T+8)*k+
      (3*V+2*T-6)*H+4*d*(H+2*(B-A)*J+2*(A-T)*j-2*A-2*B+2*L+2*T)=0 := by
  linear_combination 4*hj-(4*d+3*V+2*T-6)*hm-(8-4*B)*hk+8*w*ht

theorem normChangedE (N d q l k η R h : ℤ)
    (hn : 2*N=d*q-l*η) (he : η=k-q)
    (hd : d=1+h-k-l) (hl : l=R-q) :
    2*N=(1+h)*q-R*k := by
  linear_combination hn-l*he+q*hd-k*hl

theorem adjustedEOne (M W T A B i j z I E K d l η θ : ℝ)
    (hk : K=T*i+(A-W)*(d+η-1-j)+W*((d-l-2)/2-E+η-j+z)+M)
    (hi : i=W-θ+I+j+I*z)
    (ht : T*θ=3*M-l*W+4*η+d*A)
    (hb : B=T*I+A+W) :
    2*M=B-2*A+(T-A)*j+(B-A)*z-(4-A)*η+W*((l-d-2)/2+T-E)-K := by
  linear_combination hk+T*hi-ht-(1+z)*hb

theorem signedNormE (N H R q k D d t : ℤ)
    (hn : 2*N=H*q-R*k) (hD : D=H-R) (hd : d=D-(k-q)) (ht : t=q-R) :
    2*N=d*R+t*D := by
  linear_combination hn-q*hD-R*hd-D*ht

theorem signedCubicE (M W T t D S d A U c a b η : ℝ)
    (hm : 3*M=(T-t)*W+T*(η*(S-U)+D*U+(c-a)*b)-4*η-d*A)
    (hd : d=D-η) :
    3*M=(T-t)*W+D*(T*S-4)+d*(4-A-T*(S-U))+T*(c-a)*b := by
  linear_combination hm+(T*(S-U)-4)*hd

theorem signedSquareE (W D S t T b g d η c E u v P s z : ℝ)
    (hs : d*(E+P-s-2*z+2*u*S)=(-t-2*b)*c-2*(W+η*S-g))
    (hd : d=D-η) (hc : 2*c=2*T-2+t+d)
    (hv : E+(u+v)*S=S-b) :
    2*(W+D*S)=d*(E+b+2*v*S-P+s+2*z-t/2)-
        ((-t-2*b)*(-t-2*T+2)/2-2*g) := by
  linear_combination hs-2*S*hd-(t/2+b)*hc-2*d*hv

theorem combinedTraceE (M M0 W E T P d l c η : ℝ)
    (hj : (d+3*(l-1)+2*T-3)*M+
      ((l-T)*d-(l-1)^2-T*(l-1)-T+1)*W+2*d*P+(2*T+4*l-8)*η=0)
    (hs : 2*M=M0+(2*T-2-c-E)*W)
    (hd : d=2*c+l-2*T+2) (ht : (T-1)*(T-2)=0) :
    ((4*l+2*c-4)*E+2*c^2)*W=(4*l+2*c-4)*M0+4*d*P+(4*T+8*l-16)*η := by
  subst d
  linear_combination -2*hj+(4*l+2*c-4)*hs+4*W*ht

theorem vanishingTraceE (M W T A D S d U c a b l E u η : ℝ)
    (hm : 3*M=(l+T)*W+D*(T*S-4)+d*(4-A-T*(S-U))+T*(c-a)*b)
    (hd : d=D-η) (hc : 2*c=d-l+2*T-2)
    (hu : U=E+u*S) (ha : A=T*E+W) :
    3*M=(3*T-2-2*c)*W+η*(T*S-4)+d*T*u*S+T*(c-a)*b := by
  linear_combination hm-(T*S-4)*hd+W*hc+d*T*hu-d*ha


theorem fourthCounts (d C η B0 B2 B3 c p z j E I q R J Z m4 r4 s4 z4 j4 p4 : ℝ)
    (hd : d+η = -C)
    (hm : m4 = 1-B0+η*B3+q*J+η*Z)
    (hj : m4 = j4+s4+z4)
    (hu : r4-s4-z4 = d*(B3+Z)+(R-1-q)*J)
    (hg : p4-s4-2*z4 = B2+(1+c)*B3+(p-1-z+j-q)*J+(c+E-I)*Z) :
    r4+j4=1-B0+(R-1)*J-C*(Z+B3) ∧
    p4-z4+j4=1-B0+B2+(1+c+η)*B3+(p-1-z+j)*J+(c+η+E-I)*Z := by
  constructor
  · linear_combination hu-hj+hm+(B3+Z)*hd
  · linear_combination hg-hj+hm

theorem fourthRounding (d C η S u v g a E c θ W : ℝ)
    (hd : d+η = -C) (hs : S=E+1-a+(u+v)*S)
    (hy : d*u*S=g-c+c*a+θ-W-d*E-η*S) :
    C*u*S+(C+d)*v*S+(c+η)*a+g = d*E+η*(E+1)+c-θ+W := by
  linear_combination -hy+η*hs+(u+v)*S*hd

theorem fourthComparison (T L4 err mix self shift bound : ℝ)
    (hb : 0 ≤ bound) (he : -10 ≤ err) (he' : err ≤ 10)
    (h : (T=1 ∧ err=mix-(L4-T) ∧ 0 ≤ mix) ∨
         (T=2 ∧ err=L4-T+mix-self+shift ∧ mix ≤ 0 ∧ -self+shift ≤ bound+1)) :
    -(bound+16) ≤ L4 := by
  rcases h with ⟨ht,hc,hm⟩ | ⟨ht,hc,hm,hs⟩ <;> linarith

theorem residualBalance (t d M α β χ z X K L b : ℝ)
    (hd : 2*b=t-d) (hk : K=2*X+L)
    (hz : d*z=t*b+d*χ)
    (hf : M=β+L*z-X*t)
    (hc : 2*M=α+X*t-K*b) :
    (d+2*t)*M=t*α+d*(β+L*χ) := by
  linear_combination d*hf+t*hc+L*hz-X*t*hd-t*b*hk

theorem fourthDivisor (d N C W T M : ℤ)
    (ht : (T-1)*(T-2)=0)
    (hp : d ∣ 16*(N^4-T*N^3*C+(W+T-1)*N^2*C^2-M*N*C^3+N*C^4))
    (hq : d ∣ 4*((3*M-4*C)*C^2-(2*W+T*(T-1))*N*C+T*N^2)) :
    d ∣ 16*N*(3*N^3-2*T*N^2*C+(W+T-1)*N*C^2-C^4) := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  refine ⟨3*p+4*N*C*q, ?_⟩
  linear_combination 3*hp+4*N*C*hq+16*N^2*C^2*ht

end Letac.Smaller
#print axioms Letac.Smaller.traceG
#print axioms Letac.Smaller.eliminateG0
#print axioms Letac.Smaller.endpointG1
#print axioms Letac.Smaller.eliminateG1
#print axioms Letac.Smaller.divisorG1
#print axioms Letac.Smaller.traceE
#print axioms Letac.Smaller.solveTraceE
#print axioms Letac.Smaller.eliminateE
#print axioms Letac.Smaller.divisorE
#print axioms Letac.Smaller.scaledE
#print axioms Letac.Smaller.collisionBound
#print axioms Letac.Smaller.fixedFourth
#print axioms Letac.Smaller.jointG
#print axioms Letac.Smaller.congruenceG
#print axioms Letac.Smaller.shiftedBalance
#print axioms Letac.Smaller.solveChanged
#print axioms Letac.Smaller.activeNorm
#print axioms Letac.Smaller.jointE
#print axioms Letac.Smaller.shiftedE
#print axioms Letac.Smaller.betaElimination
#print axioms Letac.Smaller.normChangedE
#print axioms Letac.Smaller.adjustedEOne
#print axioms Letac.Smaller.signedNormE
#print axioms Letac.Smaller.signedCubicE
#print axioms Letac.Smaller.signedSquareE
#print axioms Letac.Smaller.combinedTraceE
#print axioms Letac.Smaller.vanishingTraceE
#print axioms Letac.Smaller.fourthCounts
#print axioms Letac.Smaller.fourthRounding
#print axioms Letac.Smaller.fourthComparison
#print axioms Letac.Smaller.residualBalance
#print axioms Letac.Smaller.fourthDivisor
