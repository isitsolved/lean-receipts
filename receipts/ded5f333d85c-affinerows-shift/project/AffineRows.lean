import Mathlib.Data.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Letac.AffineRows

theorem shift (a u I H e : ℝ) :
    let b := 1-a
    let g := a*b
    let v := 1-g-u
    let w := 1-2*g-I*a-H*b-e*u
    let D := a*v+b*u
    (1+e)*D-(D+e*b*u+a*w)+(1-e)*a-I*a+(I-H)*g=(2-e)*a*g ∧
    D+a*(w+e*u)=1-(1+a+H)*g+(2*a-1)*v-I*a^2 := by
  dsimp
  constructor <;> ring

theorem singles (i j r s z p I H e : ℤ)
    (hi : 0≤i) (hj : 0≤j) (hs : 0≤s) (hz : 0≤z)
    (h : i+s+z-I*z=1) (g : j+s+z-H*z=1)
    (hr : r=s+e*z) (hp : p=s+2*z) (hzero : I=0 ∨ H=0) :
    (i=1 ∧ j=1 ∧ r=0 ∧ s=0 ∧ z=0 ∧ p=0) ∨
    (i=0 ∧ j=0 ∧ r=1 ∧ s=1 ∧ z=0 ∧ p=1) ∨
    (i=I ∧ j=H ∧ r=e ∧ s=0 ∧ z=1 ∧ p=2) := by
  have hh : s+z≤1 := by
    rcases hzero with h1|h1
    · rw [h1,zero_mul] at h
      omega
    · rw [h1,zero_mul] at g
      omega
  have h2 : z=0 ∨ z=1 := by omega
  rcases h2 with h2|h2
  · subst z
    simp only [mul_zero] at h g hr hp
    have h3 : s=0 ∨ s=1 := by omega
    rcases h3 with h3|h3
    · left
      omega
    · right
      left
      omega
  · subst z
    simp only [mul_one] at h g hr hp
    right
    right
    omega

theorem third (T U l M i j r s z p e I H D B L : ℤ)
    (hd : D=4-T*i-(4-T)*j-U*r-(4-2*l-U)*s-(4-4*l-e*U-T*I-(4-T)*H)*z-2*l*p)
    (hb : 2*B=T+U-((3*T-2)*l-3*M)-D)
    (hl : L=T*i+U*(r+1)+l*(p+1-T)+M-B) :
    2*L=T*i-(4-T)*j+U*(r+1)+4-T+T*l+(2*l+U-4)*s+
      (4*l+e*U+T*I+(4-T)*H-4)*z-M := by
  rw [hl]
  linear_combination -hb + hd

theorem digits (T L a b j q : ℤ)
    (ht : T=1 ∨ T=2) (ha : 0≤a) (hb : 0≤b) (hab : a+b≤1)
    (hj : j=0 ∨ j=1) (hq : q=0 ∨ (a+b=0 ∧ 1≤T+q ∧ T+q≤2))
    (hl : L=T+q+(4-T)*a-T*b+(3-2*T)*(1-j)) :
    -1≤L ∧ L≤5 := by
  rcases ht with rfl|rfl <;> omega

theorem recover (t d T C k h S z Z m R e : ℤ)
    (ht : C=2*T-3+t+d)
    (hm : 2*m=h*C+4*(Z-k*z)) (hd : h*d=k*t+R-S-e*Z) :
    t=C-(2*T-3)-d ∧ 4*Z=4*(k*z)+2*m-h*C ∧ R=S+e*Z-k*t+h*d := by omega

theorem eliminateZ (C T t d z f V q P : ℤ)
    (ht : t=C-(2*T-3)-d)
    (hz : f+V*C-2*q*V*d=(1-t)*C+2*d*(2*z-P+q*t)) :
    d*(4*z+C-2*P+2*q*(t+V))=C^2+(V+2-2*T)*C+f := by
  linear_combination -hz + C*ht

theorem line (C T t d z f V q P I x l A i j : ℤ)
    (hz : d*(4*z+C-2*P+2*q*(t+V))=C^2+(V+2-2*T)*C+f)
    (ht : t=C-(2*T-3)-d)
    (he : 12*d*(i-j+V*z)+4*(1+t)*l-2*(x-(1-I)*C-2*q*(1+I)*d)
       -(5+3*t-2*T)*(f+V*C-2*q*V*d)-4*d*(2*A-3)=0) :
    let k := 5-3*(2*T-3)-2*T
    (3*V*(V+2-2*T)+4*l+2*(1-I)-k*V-3*f)*C+
      (12*(i-j)+6*V*P-4*l+3*f-4*(2*A-3)+q*(-6*V^2+4*(1+I)+2*V*(5-2*T)))*d+
      3*V*f+4*(1-(2*T-3))*l-2*x-k*f=0 := by
  dsimp
  linear_combination he - 3*V*hz - (4*l-3*f-3*V*C)*ht

theorem freeTrace (t d z C T H q x y s l i j A L M : ℤ)
    (hm : 12*M=4*(1-t)*l+T*(4*l-x+y+H*C-2*q*H*d)-
      4*(y-(1-H)*C-2*q*(1+H)*d)-4*d*A)
    (hl : 2*L=T*i-(4-T)*j+(A-l)*(s+q*t-t+1)+4-T+T*l+
       (l+A-4)*(s+q*t)+(4*l+(4-T)*H-4)*z-M) :
    24*L=(16*t+8*T-16)*l+48*l*z+
     (12*(T*i-(4-T)*j+A*(s+q*t-t+1)+4-T+(A-4)*(s+q*t)+((4-T)*H-4)*z)
       -T*(-x+y+H*C-2*q*H*d)+4*(y-(1-H)*C-2*q*(1+H)*d)+4*d*A) := by
  linear_combination 12*hl - hm

theorem clearDen (a B c J m l d t u v z : ℤ)
    (hj : J*l=a*t+B*d+c) (hm : m=a*t+c)
    (hz : 4*d*z=d*u+v+4*l) :
    4*d*z*J=d*(u*J+4*B)+v*J+4*m := by
  linear_combination J*hz + 4*hj - 4*hm

theorem signBound (D t v g f z : ℝ)
    (hd : D≠0) (hz : 0≤z)
    (hv : -t+v<0) (hg : 0<t^2+g*t+f)
    (he : 4*D*z=D*(-t+v)+t^2+g*t+f) :
    0<D ∧ (t^2+g*t+f≤2*t*(t-v) → D≤2*t) := by
  have pos : 0<D := by
    rcases lt_or_gt_of_ne hd with h|h
    · linarith [mul_nonneg_of_nonpos_of_nonpos h.le hv.le, mul_nonpos_of_nonpos_of_nonneg h.le hz]
    · exact h
  refine ⟨pos, ?_⟩
  intro hi
  by_contra! h
  linarith [mul_neg_of_pos_of_neg (show 0<D-2*t by linarith) hv,
    mul_nonneg pos.le hz]

theorem lambdaBound (l J n t a c b : ℝ)
    (hn : 0<n) (ht : n≤t) (hl : 0≤l)
    (hJ : 4*t≤J) (hc : 0≤c)
    (he : J*l≤a*t+c+b*t) :
    4*n*l≤a*n+c+b*n := by
  have h : (4*l-a-b)*t≤c := by nlinarith
  by_cases hh : 0≤4*l-a-b
  · linarith [mul_le_mul_of_nonneg_left ht hh]
  · nlinarith

theorem resultant (d C a b c g f m : ℤ)
    (h : a*C+b*d+c=0) (hf : d*m=C^2+g*C+f) :
    d ∣ c^2-a*c*g+f*a^2 := by
  refine ⟨a^2*m-b^2*d-2*b*c+a*g*b,?_⟩
  linear_combination -a^2*hf + (b*d+c-a*C-a*g)*h

theorem quadraticIdentity (d z t T H q P x y l : ℤ)
    (h : d*(4*z+(t+2*T-3+d)-2*P+2*q*(t+H))=
      (t+2*T-3+d)^2+(H+2-2*T)*(t+2*T-3+d)+4*l-x+y) :
    4*d*z=d*((1-2*q)*t+H*(1-2*q)-1+2*P)+t^2+(H+2*T-4)*t+
      (2*T-3)*(H-1)-x+y+4*l := by
  linear_combination h

theorem tail (a b c k : ℝ) (ha : a<0) (hb : b≤0) (hc : c≤0)
    (hk : 0≤k) (hk' : 0≤k*(k-1)) : a+b*k+c*(k*(k-1))/2<0 := by
  linarith [mul_nonpos_of_nonpos_of_nonneg hb hk, mul_nonpos_of_nonpos_of_nonneg hc hk']

theorem endpointGap (a T l M N : ℝ) (ha : 0<a) (hb : a<1)
    (ht : T=1 ∨ T=2) (hr : a^4-T*a^3+(l+T-1)*a^2-M*a+N=0) :
    -(max l (-l)+4)<N-a*M ∧ N-a*M<max l (-l)+4 := by
  have h1 : 0≤a^2 := sq_nonneg a
  have h2 : a^2≤1 := by nlinarith
  have h3 : 0≤a^3 := by nlinarith
  have h4 : a^3≤1 := by nlinarith
  have h5 : 0≤a^4 := by nlinarith
  have h6 : a^4≤1 := by nlinarith
  have hi := le_max_left l (-l)
  have hj := le_max_right l (-l)
  have hm : 0≤max l (-l) := by linarith
  have hp := mul_le_mul_of_nonneg_left h2 hm
  have hu := mul_le_mul_of_nonneg_right hi h1
  have hv := mul_le_mul_of_nonneg_right hj h1
  rcases ht with rfl|rfl <;> constructor <;> linarith

theorem rootTest (u a g x y c d : ℝ) (hb : g=a*(1-a))
    (h : d*u=a*g-x*a-y*(1-a)-c*g) :
    d*u= -y+(y-x-c)*a+(1+c)*a^2-a^3 := by
  rw [h,hb]
  ring

end Letac.AffineRows
#print axioms Letac.AffineRows.shift
#print axioms Letac.AffineRows.singles
#print axioms Letac.AffineRows.third
#print axioms Letac.AffineRows.digits
#print axioms Letac.AffineRows.recover
#print axioms Letac.AffineRows.eliminateZ
#print axioms Letac.AffineRows.line
#print axioms Letac.AffineRows.freeTrace
#print axioms Letac.AffineRows.clearDen
#print axioms Letac.AffineRows.signBound
#print axioms Letac.AffineRows.lambdaBound
#print axioms Letac.AffineRows.resultant
#print axioms Letac.AffineRows.quadraticIdentity
#print axioms Letac.AffineRows.tail
#print axioms Letac.AffineRows.endpointGap
#print axioms Letac.AffineRows.rootTest
