import LimitSystem

namespace Letac.EffectiveBounds
open Letac.LimitSystem
set_option maxHeartbeats 1500000

-- Linear elimination of the two trace equations with m₂ = 2m and η₂ = 2η.
theorem line (T W A L d b m₂ η₂ M : ℤ)
    (ht : 6*M=2*(L-T)*W+T*(L+d+2*(T-1)-m₂)-4*η₂-2*A*d)
    (hb : 4*M=2*d*b-L*m₂-2*η₂) :
    (6*b+2*(2*A-T))*d=(3*m₂+4*W+2*T)*L+T*(4*(T-1-W)-2*m₂)-2*η₂ := by
  linear_combination 2*ht-3*hb

theorem divisorSieve (α β γ L d T l y : ℤ)
    (ha : β*d=α*L+γ)
    (hb : 2*d*(1-y)=(L+2)*(L+d+2*(T-1))+l-4*(T-1)) :
    d ∣ γ^2-2*T*α*γ+l*α^2 := by
  refine ⟨β*(γ-α*L-2*T*α)+α^2*(2*(1-y)-(L+2)),?_⟩
  linear_combination -(γ-α*L-2*T*α)*ha - α^2*hb

theorem shortLine (α β γ L d B : ℤ)
    (ha : β*d=α*L+γ) (hb : |L+d|≤B ∨ |L-d|≤B) (ht : 0≤β) :
    abs (β - |α|) * |d|≤|γ|+|α| * B := by
  have main (a : ℤ) (hh : |(β-a)*d|≤|γ|+|α| * B) (he : |a| = |α|) :
      abs (β - |α|) * |d|≤|γ|+|α| * B := by
    have H := abs_abs_sub_abs_le_abs_sub β a
    rw [abs_of_nonneg ht,he] at H
    rw [abs_mul] at hh
    exact le_trans (mul_le_mul_of_nonneg_right H (abs_nonneg d)) hh
  rcases hb with h|h
  · apply main (-α) _ (abs_neg _)
    rw [show (β- -α)*d=γ+α*(L+d) by linear_combination ha]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left h (abs_nonneg α)) _
  · apply main α _ rfl
    rw [show (β-α)*d=γ+α*(L-d) by linear_combination ha]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left h (abs_nonneg α)) _

theorem remainderCollapse (a b x d z : ℤ)
    (ha : |a|≤10^310) (hb : |b|≤10^310)
    (hx : 10^400≤|x|) (hd : x^2≤1000*d)
    (he : a+b*x=z*d) : a=0 ∧ b=0 := by
  have h1 := mul_le_mul_of_nonneg_right hb (abs_nonneg x)
  have h2 := mul_le_mul_of_nonneg_right hx (abs_nonneg x)
  rw [← sq, sq_abs] at h2
  have h3 := abs_add_le a (b*x)
  rw [he,abs_mul,abs_mul] at h3
  have hd0 : 0≤d := by have H := sq_nonneg x; omega
  rw [abs_of_nonneg hd0] at h3
  have hz : z=0 := by
    by_contra hn
    have hm : 1≤|z| := by rw [abs_eq_max_neg]; omega
    have H := mul_le_mul_of_nonneg_right hm hd0
    omega
  have h4 : b*x= -a := by rw [hz] at he; linarith
  have h5 := congrArg abs h4
  rw [abs_mul,abs_neg] at h5
  have hb0 : b=0 := by
    by_contra hn
    have hm : 1≤|b| := by rw [abs_eq_max_neg]; omega
    have H := mul_le_mul_of_nonneg_right hm (abs_nonneg x)
    omega
  rw [hb0] at h4
  exact ⟨by linarith,hb0⟩

theorem effectiveObstruction (h T G P Z : ℤ) (J : ℝ)
    (hh : h=1 ∨ h=2) (ht : T=1 ∨ T=2)
    (hg : 1≤G) (hl : 3*G+2*T-4*h*T≤P) (hu : P≤3*G+2*T)
    (hp : T*P≤6*h*(2-T)+6*(4-T)-2*T*T)
    (he : 4*(2*T-7)≤3*Z-T*P+4*T*T) (hf : 3*Z-T*P+4*T*T≤h*T)
    (hz : Z≠0) (hj : 0≤J)
    (hflat : 3*Z-T*P+4*T*T=0 → J=4+h ∨ J=4+2*h)
    (a b x d z : ℤ) (scale : ℝ) (hs : scale≠0)
    (ha : |a|≤10^310) (hb : |b|≤10^310)
    (hx : 10^400≤|x|) (hd : x^2≤1000*d)
    (heq : a+b*x=z*d)
    (h₁ : (a:ℝ)=scale*(remR h T G P Z J).1)
    (h₂ : (b:ℝ)=scale*(remR h T G P Z J).2) : False := by
  obtain ⟨rfl,rfl⟩ := remainderCollapse a b x d z ha hb hx hd heq
  rw [Int.cast_zero] at h₁ h₂
  have h1 := (mul_eq_zero.mp h₁.symm).resolve_left hs
  have h2 := (mul_eq_zero.mp h₂.symm).resolve_left hs
  obtain ⟨c,hc⟩ := exactDivision h T G P Z J
  apply limitImpossible h T G P Z J hh ht hg hl hu hp he hf hz hj hflat
  refine ⟨c,fun t => ?_⟩
  rw [hc t,h1,h2]
  ring

theorem quadraticGap (x P G Z T q h : ℝ)
    (hn : x^2+(2*T-P)*x+2*Z=4*h*q*G)
    (hh : 1≤h) (hq : 0<q) (hx : 0<x^2)
    (he : |(2*T-P)*x+2*Z|≤x^2/2) :
    0<G ∧ x^2≤8*h*q*G ∧ 2*h*q*G≤x^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  have hg : 0<G := by
    by_contra! hG
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤h*q by nlinarith) hG]
  exact ⟨hg,by linarith,by linarith⟩

theorem shiftExact (X h q x D : ℤ)
    (he : |2*h*X-(4*h*q+3*x+D)|<1) : 2*h*X=4*h*q+3*x+D := by
  rw [abs_lt] at he
  omega

theorem finalRound (a b : ℤ) (h : (a:ℝ)<(b:ℝ)+1) : a≤b := by
  have h' : a<b+1 := by exact_mod_cast h
  omega

theorem firstBranchIdentity (l t D R G P m : ℝ)
    (hr : G+2*P=R+4*D) :
    R-(R+4*D)*t=(m+D*l+R)+(3*m-D*l-G*t)-2*(2*m+P*t) := by
  linear_combination t*hr

theorem normCancel (l t D R m : ℝ) :
    m*(1-t)=(m+D*l+R)*(1-t)-D*(l*(1-t)+4*t)-(R-(R+4*D)*t) := by ring

theorem activeSign (l t h : ℝ) :
    3*l+4*h*t=l*(3+h*(t-1))-h*(l*(t-1)-4*t) := by ring

theorem exceptional (L q η : ℝ) :
    4*(L*(η+q)+4*q*η)=(q+3*η)*(6*q-2*η)+(4*L-6*q+6*η)*(η+q) := by ring

theorem rowGrowth (L d r p z h W m T : ℝ)
    (he : d*(2*(r-p+h*z)+L+2)=(L+2)*(L+2*(T-1))-4*(W+m)) :
    2*d*r=L*(L+d)-2*d*(L+h*z)+2*T*L+4*(T-1)-4*(W+m)+2*d*(p-1) := by
  linear_combination he

theorem massTrace (h T g Q F Z P p A K u v : ℝ)
    (ha : 3*Z=T*P+4*h*T*F+4*h*g*Q-4*T^2+u)
    (hb : Z+T*P= -4*h*T*F+8*h*(A-T)*p+8*K+4*h*g*Q-4*T^2+v) :
    4*T*P=4*(-4*h*T*F+6*h*(A-T)*p+6*K+2*h*g*Q-2*T^2)+3*v-u := by
  linear_combination 3*hb-ha

theorem separatedInteger (x y : ℤ) (hy : |y| < |x|) (h : x ∣ y) :
    y=0 := by
  by_contra hn
  obtain ⟨k,rfl⟩ := h
  have hk : k≠0 := by intro hf; simp [hf] at hn
  have hk' : 1≤|k| := by rw [abs_eq_max_neg]; omega
  rw [abs_mul] at hy
  linarith [mul_le_mul_of_nonneg_left hk' (abs_nonneg x)]

theorem countCollapse (B n q q₁ x : ℝ)
    (hn : n=q+q₁) (hx : x=q₁-3*q) (hb : B≤n) (hp : 0≤B)
    (hs : |x|≤n/200) :
    24*n/100≤q ∧ q≤26*n/100 ∧ B≤5*q := by
  rw [abs_le] at hs
  constructor
  · linarith
  constructor <;> linarith

end Letac.EffectiveBounds
#print axioms Letac.EffectiveBounds.line
#print axioms Letac.EffectiveBounds.divisorSieve
#print axioms Letac.EffectiveBounds.shortLine
#print axioms Letac.EffectiveBounds.remainderCollapse
#print axioms Letac.EffectiveBounds.effectiveObstruction
#print axioms Letac.EffectiveBounds.quadraticGap
#print axioms Letac.EffectiveBounds.shiftExact
#print axioms Letac.EffectiveBounds.finalRound
#print axioms Letac.EffectiveBounds.firstBranchIdentity
#print axioms Letac.EffectiveBounds.normCancel
#print axioms Letac.EffectiveBounds.activeSign
#print axioms Letac.EffectiveBounds.exceptional
#print axioms Letac.EffectiveBounds.rowGrowth
#print axioms Letac.EffectiveBounds.massTrace
#print axioms Letac.EffectiveBounds.separatedInteger
#print axioms Letac.EffectiveBounds.countCollapse
