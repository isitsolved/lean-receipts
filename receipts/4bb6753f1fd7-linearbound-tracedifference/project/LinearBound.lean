import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Letac.LinearBound

theorem traceDifference (A T B W M I L m d c e k h H η r i p z j r₁ i₁ p₁ z₁ j₁ V : ℝ)
    (hk : k=1+e) (hh : h=2-e) (hw : h*W=I*T+e*A-B)
    (hz : z₁+j₁-k*(z+j)=H-e) (he : H=h*η)
    (hi : i₁+p₁-k*(i+p)=(I+2)*(z₁-k*z)+j₁-k*j+h*m-1)
    (hr : r₁-k*r=p₁-k*p-h*(z₁-k*z)+e+h*(d-c)+I)
    (hm : 3*M=(L-T)*W+T*(c-m)-4*η-A*d)
    (hc : 2*c=L+d+2*(T-1)) :
    let J := T*i+(A+W)*(r+1)-W*(p-1)+V+(T-1)*W+M
    let J₁ := T*i₁+(A+W)*(r₁+k)-W*(p₁+I-1)+k*V+3*((T-1)*W+M)
    J₁-k*J=(A-T)*(p₁-k*p-h*c)+(B+T-2*A)*(z₁-k*z)+(T-4)*H-T*k+A*(e+I)+
      h*(-2*M+W*(L+d)/2) - h*W*T := by
  dsimp
  linear_combination T*hi + (A+W)*hr + h*hm - (z₁-k*z)*hw + T*hz + 4*he +
    (-A*(z₁-k*z)-((T-1)*W+M))*hh +
    (T - W - ((T-1)*W+M))*hk - h*W/2*hc

theorem firstTrace (M T A B W i j r s z J e : ℝ)
    (hm : M=T*i+(2*A-T)*r+(A-T)*(s+e*z-r)+A+4-T-(4-T)*j-2*J+
      (B-4-e*(A-T))*z-(T-1+s+e*z-r+(2-e)*z)*W) :
    M=T*i+(A+W)*r-(W+T-A)*s-(4+2*W-B)*z+A+4-T-(4-T)*j-2*J-(T-1)*W := by
  linear_combination hm

theorem secondProjection (d L r p h z W m T : ℝ)
    (h₁ : 2*d*(1-(p-r-L-1-h*z))=(L+2)*(L+d+2*(T-1))-4*(W+m)) :
    d*(2*(r-p+h*z)+L+2)=(L+2)*(L+2*(T-1))-4*(W+m) := by
  linear_combination h₁

theorem largeRatio (h l t v : ℝ) (hh : 0<h)
    (h₁ : 4*l= -h*(3+t)) (h₂ : v= -l*t)
    (h₃ : 5*l+4*h+v=0) : t=1 ∧ l= -h ∧ v=h := by
  have he : h*(t-1)^2=0 := by
    linear_combination (t-5)*h₁ - 4*h₂ + 4*h₃
  have hu := (mul_eq_zero.mp he).resolve_left (ne_of_gt hh)
  have ht : t=1 := by nlinarith
  subst t
  exact ⟨rfl, by linarith, by linarith⟩

theorem secondPositive (h e k l t v : ℝ) (he : e=0 ∨ e=1)
    (hh : h=2-e) (hk : k=1+e) (hl : 4*l= -h*(3+t)) (hv : v= -l*t) :
    0 < k*(e-l)-h^2*t+h*(v-l)/2 := by
  subst v h k
  rcases he with rfl | rfl
  · have hx : l= -(3+t)/2 := by linarith
    rw [hx]
    nlinarith [sq_nonneg (2*t-3)]
  · have hx : l= -(3+t)/4 := by linarith
    rw [hx]
    nlinarith [sq_nonneg t]

theorem impossibleFirst (h r : ℝ) (hh : 0<h) (hr : 2 ≤ r)
    (hp : h*(2*(r+h)-h)=(-h)^2) : False := by nlinarith

theorem boundedSmallS (D R G l t M : ℝ) (hd : 0<D) (_hr : 0<R)
    (hg : 0<G) (he : G<9*R) (hl : l≤1)
    (hm : M= -D*l-R) (h₁ : 3*M=D*l+G*t) (h₂ : l*(t-1)=4*t) :
    0<t ∧ t<1 ∧ l<0 := by
  have ht : t<1 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)]
  have hu : 0<t := by
    by_contra! h
    have h₃ : -1 ≤ 3*t := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht.le)]
    have h₄ : 0≤l := by
      by_contra! hn
      nlinarith [mul_pos_of_neg_of_neg hn (sub_neg.mpr ht)]
    nlinarith [mul_nonneg hd.le h₄, mul_le_mul_of_nonneg_left h₃ hg.le]
  refine ⟨hu,ht,?_⟩
  by_contra! h
  nlinarith [mul_nonneg h (sub_nonneg.mpr ht.le)]

theorem positiveSmallS (l t e h : ℝ) (he : e=0 ∨ e=1) (hh : h=2-e)
    (ht : 0<t) (hl : l<0) (hx : l*(t-1)=4*t) :
    0 < 3*(e-l)-(h+2)*h*t-h*e := by
  subst h
  rcases he with rfl | rfl <;> nlinarith [mul_neg_of_neg_of_pos hl ht]

theorem smallSContradiction (D R G P l t M : ℝ) (_hd : 0<D) (hp : 0<P)
    (hg : G+2*P=R+4*D) (ht : 0<t) (hm : M= -D*l-R)
    (h₁ : 3*M=D*l+G*t) (h₂ : l*(t-1)=4*t) (h₃ : 2*M= -P*t) :
    False := by
  have h₄ : R=(R+4*D)*t := by linear_combination h₁ + hm - 2*h₃ + t*hg
  have h₅ : M*(t-1)=0 := by linear_combination (t-1)*hm + h₄ - D*h₂
  rcases mul_eq_zero.mp h₅ with h|h
  · nlinarith [mul_pos hp ht]
  · have hh : t=1 := by linarith
    subst t
    linarith

theorem boundedSmallR (C R G l t h : ℝ) (hc : 0≤C) (hr : 0<R)
    (hg : G<3*R) (hh : 0<h) (hl : 0≤l)
    (h₁ : -4*C*l=3*R+G*t) (h₂ : l*(1+t)= -2*h*t) : False := by
  have ht : t≤0 := by
    by_contra! hn
    nlinarith [mul_pos hh hn,mul_nonneg hl hn.le]
  have hu : -1<t := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hl (show 1+t≤0 by linarith),
      mul_neg_of_pos_of_neg hh (show t<0 by linarith)]
  nlinarith [mul_le_mul_of_nonpos_right hg.le ht,mul_nonneg hc hl,
    mul_pos hr (show 0<1+t by linarith)]

theorem exceptional (B l t : ℝ) (hb : B=1 ∨ B=2) (hl : 0≤l)
    (ht : -1≤3*t) (h₁ : 4*l=3*(4-B)+(B-8)*t)
    (h₂ : l*(1+t)= -4*t) : B=2 ∧ l=2 ∧ 3*t= -1 := by
  have hu : l≤2 := by nlinarith [mul_nonneg hl (show 0≤1+3*t by linarith)]
  have hn : t≤0 := by nlinarith
  rcases hb with rfl|rfl
  · linarith
  · have hh : (3*t+1)*(t-3)=0 := by
      linear_combination (1+t)/2*h₁ - 2*h₂
    rcases mul_eq_zero.mp hh with h|h
    · exact ⟨rfl, by linarith, by linarith⟩
    · linarith

theorem exceptionalFactor (L q eta E : ℝ) (he : 4*L=6*q-6*eta+E) :
    4*(L*(eta+q)+4*eta*q)=(q+3*eta)*(6*q-2*eta)+E*(eta+q) := by
  linear_combination (eta+q)*he

theorem largeSecond (q l t v : ℝ) (_hq : 0≤q)
    (ht : 0<t) (ht' : 0<l)
    (he : -l*t+q*v=0) (hs : q=0) : False := by
  subst q
  nlinarith

theorem fixedReduction (A W M T I L eta Z c d m : ℝ)
    (hm : 3*M=(L-T)*W+T*(c-m)-4*eta-A*d)
    (ha : m= -(I+2)*eta) (hc : c= -2*eta) (hd : d= -4*eta-L)
    (hz : Z=M+T*W/3) :
    3*Z=(A+W)*L+(T*I-4+4*A)*eta := by
  subst m c d Z
  linear_combination hm

theorem fixedOther (A W M T I L eta Z h c d m : ℝ)
    (hm : 3*M=(L-T)*W+T*(c-m)-4*eta-A*d)
    (ha : m= -(I+2)*eta) (hc : c= L+h*eta) (hd : d= L+2*h*eta)
    (hz : Z=M+T*W/3) :
    3*Z=(W+T-A)*L+(T*(I+2+h)-4-2*h*A)*eta := by
  subst m c d Z
  linear_combination hm

theorem traceLimit (A T B W P t l : ℝ)
    (hp : P=4+2*W-B) (ht : l*(t-1)=4*t) :
    (W+T-A)*l*(1-t)/2+(B+2*T-2*A-4)*t= -P*t := by
  subst P
  linear_combination -(W+T-A)/2*ht

end Letac.LinearBound
#print axioms Letac.LinearBound.traceDifference
#print axioms Letac.LinearBound.firstTrace
#print axioms Letac.LinearBound.secondProjection
#print axioms Letac.LinearBound.largeRatio
#print axioms Letac.LinearBound.secondPositive
#print axioms Letac.LinearBound.impossibleFirst
#print axioms Letac.LinearBound.boundedSmallS
#print axioms Letac.LinearBound.positiveSmallS
#print axioms Letac.LinearBound.smallSContradiction
#print axioms Letac.LinearBound.boundedSmallR
#print axioms Letac.LinearBound.exceptional
#print axioms Letac.LinearBound.exceptionalFactor
#print axioms Letac.LinearBound.largeSecond
#print axioms Letac.LinearBound.fixedReduction
#print axioms Letac.LinearBound.fixedOther
#print axioms Letac.LinearBound.traceLimit
