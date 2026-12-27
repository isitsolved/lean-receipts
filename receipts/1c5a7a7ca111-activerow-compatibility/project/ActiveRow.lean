import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace Letac.ActiveRow
-- Primed variables denote active rows. Deltas refer to those rows as well.
theorem switchedTrace (T A I h W B a a' p p' r r' j j' z z' : ℝ)
    (hw : T*(1-(I+2))+h*(A+W)=2*A-T-B)
    (hz : z'-z=j-j')
    (hi : a'+p'-(a+p)=(I+2)*(z'-z)+j'-j)
    (hr : r'-p'-(r-p)= -h*(z'-z)) :
    T*(a'-a)+(A+W)*(r'-r)-W*(p'-p)=
      (2*A-T-B)*(j'-j)+(A-T)*(p'-p) := by
  linear_combination T*hi+(A+W)*hr+(T*(I+2)-h*(A+W))*hz+(j'-j)*hw

theorem generalDifference (e h T A B I W L d c H m M dz dj di dp dr G : ℝ)
    (hk : h=2-e) (hw : h*W=I*T+e*A-B)
    (hc : 2*c=L+d+2*(T-1))
    (hm : 3*h*M=h*(L-T)*W+h*T*(c-m)-4*H-h*A*d)
    (hz : dz=H-e-dj)
    (hi : di+dp=(I+2)*dz+dj+h*m-1)
    (hr : dr=dp-h*dz+e+h*(d-c)+I)
    (hg : G=T*di+(A+W)*dr-W*(dp+I+e)+h*((T-1)*W+M)) :
    2*G=2*((B+2*T-2*A-4)*H-(B+T-2*A)*(e+dj)-T*(1+e)+A*(e+I)
      +(A-T)*(dp-h*c))+h*(W*(L+d-2*T)-4*M) := by
  linear_combination 2*hg+2*T*hi+2*(A+W)*hr+2*hm-
    2*dz*hw+2*(B+2*T-2*A)*hz-2*A*dz*hk-h*W*hc

theorem cancellation (J J₀ J₁ T A B k j j' j₁ p p' p₁ h c E : ℝ)
    (hs : J=J₀+(2*A-T-B)*(j'-j)+(A-T)*(p'-p))
    (ht : J₁-k*J=E-(B+T-2*A)*(j₁-k*j')+(A-T)*(p₁-k*p'-h*c)) :
    J₁=k*J₀+(B+T-2*A)*(k*j-j₁)+E+(A-T)*(p₁-k*p-h*c) := by
  linear_combination ht+k*hs

theorem forcePositive (p y s z t r h : ℝ)
    (hs : 0≤s) (hp : 0≤p) (hy : y=p-s-2*z) (hr : r=p-y-t-h*z)
    (ht : y+t+h*z<0 ∨ t<(2-h)*z) : 0<r := by
  rcases ht with H|H <;> linarith

theorem activeCount (k h I e d c R R' R₁ z z' z₁ p₁ r₁ : ℝ)
    (hs : R'+h*z'=R+h*z)
    (hr : R₁-k*R'= -h*(z₁-k*z')+e+h*(d-c)+I)
    (hp : R₁=r₁-p₁) :
    r₁-p₁=k*R-h*(z₁-k*z)+e+h*(d-c)+I := by
  linear_combination hr+k*hs-hp

theorem normShift (k h L q q₁ N d t : ℝ)
    (hn : 2*h*N=L*(q₁-k*q)+h*q*d)
    (ht : t=k*(L+1)-h*d) :
    q₁*L=q*(t-k)+2*h*N := by
  linear_combination -hn-q*ht

theorem negativeDivisor (d R h z L w m T : ℝ)
    (hd : d<0) (hm : m+w ≤ -1)
    (ht : (L+2)*(L+2*(T-1)) ≥ -1)
    (hy : d*(2*(R+h*z)+L+2)=(L+2)*(L+2*(T-1))-4*(w+m)) :
    2*(R+h*z)+L+2 < 0 := by
  by_contra! hh
  have hh' := mul_nonpos_of_nonpos_of_nonneg hd.le hh
  linarith

theorem shiftedRatio (q j t L k E v u : ℝ)
    (ht : 0≤t) (hk : 0≤k) (hv : v*j≤4*q) (hu : 4*q≤u*j)
    (hn : j*L=q*(t-k)+j*E) (hj : 0<j) :
    v*t-u*k+4*E ≤ 4*L ∧ 4*L ≤ u*t-v*k+4*E := by
  have a := mul_le_mul_of_nonneg_right hv ht
  have b := mul_le_mul_of_nonneg_right hu hk
  have c := mul_le_mul_of_nonneg_right hv hk
  have f := mul_le_mul_of_nonneg_right hu ht
  constructor
  · apply le_of_mul_le_mul_left _ hj
    linarith
  · apply le_of_mul_le_mul_left _ hj
    linarith

theorem elimination (a b x u v : ℝ) (ha : 0<a) (hb : b<0)
    (hp : 0≤a*x+u) (hn : 0≤b*x+v) : 0≤a*v-b*u := by
  linarith [mul_nonneg ha.le hn, mul_nonneg (neg_nonneg.mpr hb.le) hp]

theorem exceptional (q j L d N M D δ E : ℝ)
    (hd : D=L-2*q) (hs : δ=d-L-2*(j-q))
    (ht : 6*M=L-3*d-E)
    (hn : 4*N=L*(j-q)+2*q*d) :
    6*q*M= -D*(q-j)-q*δ-q*E-4*N := by
  linear_combination q*ht+hn+(q-j)*hd+q*hs

theorem exceptionalBound (M N : ℝ)
    (hm : 6*|M|≤|M|+77+4*|N|/97) (hn : 3*|N|≤|M|+2) :
    |M| < 16 := by linarith

theorem exceptionalIntegers (N M : ℤ)
    (hn : N ≠ 0) (hm : -15≤M ∧ M≤15)
    (hr : (0<N ∧ 341*N-7<100*M ∧ 100*M<346*N-5) ∨
          (N<0 ∧ 346*N-7<100*M ∧ 100*M<341*N-5)) : False := by
  have cases : N = -4 ∨ N = -3 ∨ N = -2 ∨ N = -1 ∨ N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 := by omega
  rcases cases with h|h|h|h|h|h|h|h <;> subst N <;> omega

theorem combine (u v f g l w X Y : ℝ)
    (hu : 0≤u) (hv : 0≤v) (hf : 0≤f) (hg : 0≤g)
    (hy : Y≤0.36*v+0.34*g+0.8)
    (ha : 3*X≥0.50*u-1.05*v+0.92*f-g-2.3-0.002*Y)
    (hb : X≤ -0.23*u+1.16*v-0.92*l+w+0.24*f+7.2+0.12*Y)
    (hw : w≤2) :
    0.39*u+0.066*f+0.92*l ≤ 1.56*v+0.38*g+10.2 := by
  linarith

theorem ratioCap (v j q : ℝ)
    (hj : 2≤j) (hq : q≤3*j+1) (hv : v*(j-1.44)≤4.72*q+3.2) :
    v≤65 := by
  by_contra! hh
  nlinarith [mul_pos (sub_pos.mpr hh) (show 0<j-1.44 by linarith)]

theorem compatibility (T A h k p y G Z F P B E₁ E₂ E₃ : ℝ)
    (hk : h+k=3)
    (ha : 3*Z=T*P+F+4*B-4*T^2+E₁)
    (hb : Z+T*P= -F+8*h*(A-T)*p+8*(2*A-T)+4*B-4*T^2+E₂)
    (hc : Z=2*B+2*A+T*(G-2*T)+2*(A-T)*(y-k*p)+E₃) :
    4*(T*G-2*(A-T)*(1+3*p-y))=E₁+E₂-4*E₃ := by
  linear_combination ha+hb-4*hc+8*(A-T)*p*hk

theorem traceGap (A T G p y : ℝ) (ha : A≤T) (ht : 1≤T)
    (hg : 1≤G) (hp : 0≤p) (hy : y≤1) :
    1 ≤ T*G-2*(A-T)*(1+3*p-y) := by
  have hm := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha)
    (show 0≤1+3*p-y by linarith)
  nlinarith

theorem lastGap (G p y : ℝ) (hp : p≤1) (hy : 0≤y)
    (hc : G=2*(1+3*p-y)) : G≤8 := by linarith

end Letac.ActiveRow
#print axioms Letac.ActiveRow.switchedTrace
#print axioms Letac.ActiveRow.generalDifference
#print axioms Letac.ActiveRow.cancellation
#print axioms Letac.ActiveRow.forcePositive
#print axioms Letac.ActiveRow.activeCount
#print axioms Letac.ActiveRow.normShift
#print axioms Letac.ActiveRow.negativeDivisor
#print axioms Letac.ActiveRow.shiftedRatio
#print axioms Letac.ActiveRow.elimination
#print axioms Letac.ActiveRow.exceptional
#print axioms Letac.ActiveRow.exceptionalBound
#print axioms Letac.ActiveRow.exceptionalIntegers
#print axioms Letac.ActiveRow.combine
#print axioms Letac.ActiveRow.ratioCap
#print axioms Letac.ActiveRow.compatibility
#print axioms Letac.ActiveRow.traceGap
#print axioms Letac.ActiveRow.lastGap
