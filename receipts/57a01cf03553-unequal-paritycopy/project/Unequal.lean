import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Letac.Unequal
set_option maxHeartbeats 1300000

theorem firstDouble (r s z : ℤ)
    (hs : 0 ≤ s ∧ s ≤ 1)
    (hr : r = z) (h : s + 2*z = 2) :
    r = 1 ∧ s = 0 ∧ z = 1 := by omega

theorem parityCopy (s s₀ z z₀ q : ℤ)
    (hs : 0 ≤ s ∧ s ≤ 1) (ho : 0 ≤ s₀ ∧ s₀ ≤ 1)
    (h : s+2*z-2*q=s₀+2*z₀) : s=s₀ ∧ z-q=z₀ := by omega

theorem oddMixed (T μ I s γ k m : ℤ)
    (hT : T = 1 ∨ T = 2) (hm : -1 ≤ μ ∧ μ ≤ 1)
    (h₂ : 2*k = μ*T+I) (h₄ : 4*m = μ^2*T+2*μ*I+4*s*γ) :
    μ = 0 ∧ 2*k = I := by
  have aux : μ = -1 ∨ μ = 0 ∨ μ = 1 := by omega
  have h : 4*(m-s*γ) = μ^2*T+2*μ*I := by linear_combination h₄
  rcases aux with h'|h'|h' <;> subst μ <;> rcases hT with h'|h' <;>
    subst T <;> norm_num at h h₂ ⊢ <;> omega

theorem seventhParity (T μ I s γ k n : ℤ)
    (hT : T = 1 ∨ T = 2) (hm : μ = -1 ∨ μ = 1)
    (h₂ : 2*k = μ*T+I) (h₇ : 2*n = 3*(μ^2*T+2*μ*I+4*s*γ)) :
    T = 2 ∧ 2 ∣ I := by
  have h : 2*(n-6*s*γ) = 3*(μ^2*T+2*μ*I) := by linear_combination h₇
  rcases hm with he|he <;> subst μ <;> norm_num at h h₂ <;> omega

theorem evenMiddle (A B D I s μ M x y : ℤ)
    (hc : 2*x=μ*A+s*D) (hl : 2*y=μ*B+D+s*I)
    (hm : M=A-I-s*B) (hi : 2 ∣ I) : 2 ∣ μ*M := by
  obtain ⟨k,hk⟩ := hi
  refine ⟨x-s*y+(s^2-μ)*k, ?_⟩
  linear_combination μ*hm-hc+s*hl+(s^2-μ)*hk

theorem mixedRestriction (p q e t δ σ : ℤ)
    (he : e = 1 ∨ e = -1) (hd : δ = 0 ∨ δ = -1)
    (hp : -1 ≤ p ∧ p ≤ 1) (hs : -1 ≤ σ ∧ σ ≤ 1)
    (hq : p-q=(2*t+δ)*e) (hv : σ=2*p-(3*t+δ)*e) :
    -1 ≤ t ∧ t ≤ 1 ∧ q=p-(2*t+δ)*e := by
  rcases he with he|he <;> subst e <;> simp at * <;> omega

theorem traceCoefficient (C s T B L d μ : ℤ)
    (ht : T=C+s) (h : T*C-L=B+C^2+d*μ) :
    L=s*C-B-d*μ := by linear_combination C*ht-h

theorem fourthBit (i j S C k e : ℤ)
    (hs : S=0 ∨ S=1) (hk : k=0 ∨ k=1) (hc : C=1+2*k-S)
    (he : e-i-j+(S+k)*(C-1-k)=0) : e=i+j+S-k := by
  subst C
  rcases hs with hs|hs <;> rcases hk with hk|hk <;>
    subst S k <;> norm_num at he ⊢ <;> omega

theorem mixedDivisor (C D s t d γ : ℤ)
    (h : D+s*t+C*t=C*t+d*γ) : d ∣ D+s*t := by
  exact ⟨γ, by linear_combination h⟩

theorem fieldPolynomial (a V t z A B C d s : ℝ)
    (ha : a^3=A+B*a+C*a^2+d*V) (hv : (a-s)*(V-t)=z) :
    (a-s)*(a^3-C*a^2-B*a-A-d*t)-d*z=0 := by
  linear_combination (a-s)*ha+d*hv

theorem transferFourth (I j R W β e i₀ j₀ S A B d D t ν s w r k : ℤ)
    (h₀ : j+β*W+e+(S+k)*A-(r-ν*w)*D=1)
    (h₁ : I-j-e*(1+k)+i₀+j₀+(S+k)*(1+B)+β*w-(r-ν*w)*t=0)
    (hv : R+ν*W+(S+k)*d+ν*s*w+(1-s)*r=0) :
    j+β*W=1-e-(S+k)*A+(r-ν*w)*D ∧
    I+β*W=1-e-(S+k)*A+(r-ν*w)*D+e*(1+k)-i₀-j₀-(S+k)*(1+B)-β*w+(r-ν*w)*t ∧
    R+ν*W= -(S+k)*d-ν*s*w-(1-s)*r := by
  refine ⟨?_,?_,?_⟩
  · linear_combination h₀
  · linear_combination h₀+h₁
  · linear_combination hv

theorem transferCounts (r w d ν : ℤ)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (hd : -5 ≤ d ∧ d ≤ 5)
    (he : d= -r-ν*w) (hc : ν=1 ∨ (ν= -1 ∧ (r ≤ 1 ∨ w ≤ 1))) :
    r ≤ 6 ∧ w ≤ 6 := by
  rcases hc with h|⟨h,h'⟩ <;> subst ν <;> simp at he <;> omega

theorem integerShift (s t a V z : ℝ)
    (ha : 0 < a ∧ a < 1) (hv : -1 < V ∧ V < 1)
    (hs : -2 ≤ s ∧ s ≤ 2) (ht : -1 ≤ t ∧ t ≤ 1)
    (hz : z=(a-s)*(V-t)) : -6 < z ∧ z < 6 := by
  have p : 0 < 3+(a-s) := by linarith
  have q : 0 < 3-(a-s) := by linarith
  have r : 0 < 2+(V-t) := by linarith
  have u : 0 < 2-(V-t) := by linarith
  constructor
  · linarith [mul_pos p r, mul_pos q u]
  · linarith [mul_pos q r, mul_pos p u]

theorem primaryDifferences (V d x h I J s z r R W P Q i j k : ℤ)
    (hn : 3*d+1-2*V+x+I-h-J=0)
    (hf : (s+k+2*z)*d+r-V+R+i-P-W-j+Q=0) :
    I-J=2*V-3*d-1-x+h ∧ i-j=V-(s+k+2*z)*d-r-R+P+W-Q := by
  constructor
  · linear_combination hn
  · linear_combination hf

theorem primaryProjection (C D y h μ s z i j S W Q k : ℤ)
    (hn : 3*C-3-2*k-D+y+2*h-D-2*μ=0)
    (hf : (s+k)*(C-1-k)+2*z*(C-1)-z*D-i-j+S+2*(W+j-Q)-μ=0) :
    2*((s+k)*(C-1-k)+2*z*(C-1)-z*D-(i+j)+S+2*(W+j-Q))=3*C-3-2*k-2*D+y+2*h := by
  linear_combination 2*hf-hn

theorem singleCounts (i j E : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hz : i*j=0) (hd : i-j=E) :
    i=max E 0 ∧ j=max (-E) 0 := by
  rcases mul_eq_zero.mp hz with h|h <;> omega

theorem betweenMultiples (m v : ℝ) (n k : ℤ) (hv : 0 < v)
    (h₀ : (k : ℝ)*v < m) (h₁ : m < ((k : ℝ)+1)*v) : m ≠ (n : ℝ)*v := by
  intro he
  subst m
  have ha := (mul_lt_mul_iff_left₀ hv).mp h₀
  have hb := (mul_lt_mul_iff_left₀ hv).mp h₁
  have h : k < n := by exact_mod_cast ha
  have h' : n < k+1 := by exact_mod_cast hb
  omega

theorem positiveCell (a l m : ℝ) (hm : 0 < m)
    (lo : l/m<a) (hi : a<(l+1)/m) :
    ∃ x : ℝ, 0<x ∧ a*(m*(1+x))=l+(l+1)*x := by
  have h : 0 < l+1-a*m := by linarith [(lt_div_iff₀ hm).mp hi]
  have k : 0 < a*m-l := by linarith [(div_lt_iff₀ hm).mp lo]
  refine ⟨(a*m-l)/(l+1-a*m), div_pos k h, ?_⟩
  linear_combination -div_mul_cancel₀ (a*m-l) (ne_of_gt h)

theorem incompatible (i j x y : ℤ) (hj : 0 ≤ j) (hxy : x*y=0)
    (ha : x-2*i=1 ∨ x-2*i= -1) (hb : 0 < y-2*j) : False := by
  rcases mul_eq_zero.mp hxy with h|h <;> omega

theorem additionOverflow (a s w : ℝ) (ha : a < 1) (hs : s ≤ -1)
    (hw : 0 < w) (hm : (a-s)*w=a) :
    1 < 1-a+(1-2*s)*w := by
  linarith [mul_pos (show 0 < 1-s-a by linarith) hw]

theorem fifthRow (a b c w : ℝ) (hb : b=1-a) (hc : c=b^2)
    (hw : w=b^3) (ha : w*(1+a)=a) :
    1-(a*w+a*w+a*c+b*w)=b-c+w := by
  subst b c
  linear_combination -ha-hw

end Letac.Unequal

#print axioms Letac.Unequal.firstDouble
#print axioms Letac.Unequal.parityCopy
#print axioms Letac.Unequal.oddMixed
#print axioms Letac.Unequal.seventhParity
#print axioms Letac.Unequal.evenMiddle
#print axioms Letac.Unequal.mixedRestriction
#print axioms Letac.Unequal.traceCoefficient
#print axioms Letac.Unequal.fourthBit
#print axioms Letac.Unequal.mixedDivisor
#print axioms Letac.Unequal.fieldPolynomial
#print axioms Letac.Unequal.transferFourth
#print axioms Letac.Unequal.transferCounts
#print axioms Letac.Unequal.integerShift
#print axioms Letac.Unequal.primaryDifferences
#print axioms Letac.Unequal.primaryProjection
#print axioms Letac.Unequal.singleCounts
#print axioms Letac.Unequal.betweenMultiples
#print axioms Letac.Unequal.positiveCell
#print axioms Letac.Unequal.incompatible
#print axioms Letac.Unequal.additionOverflow
#print axioms Letac.Unequal.fifthRow
