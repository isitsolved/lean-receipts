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

namespace Letac.TripleCount

theorem firstProjection (a u V i j r s z p U L y b₀ e q : ℝ)
    (hn : j+z=q+1) (ht : L=s+e*z-r-1) (hy : y=p-s-2*z)
    (hb : b₀=i+p-U*z-j) (hu : u=V*a^2)
    (hm : i*a+j*(1-a)+r*u+s*(a^2-u)+z*(1-U*a+2*a^2-e*u)+
        p*a*(1-a)+a*(a^2-u)+(1-a)*u=1) :
    a*b₀= -q+a^2*(y-a+(L+2*a)*V) := by
  subst u
  linear_combination hm - hn + a*hb - a^2*hy - V*a^2*ht

theorem scalar (L d b W T A M S a V g kap eta m N q : ℝ)
    (hb : b=1-a) (hm : m= -eta*S+g+a*((L+d)/2+T-1-d*V))
    (hM : 3*M=(L-T)*W+T*((L+d)/2+T-1-m)-4*eta-A*d)
    (hN : M=N*S+kap) (hn : 2*N=L*eta+q*d) :
    (2*W+T*b)*L=6*N*S+d*(2*A-T+T*a*(1-2*V))+
       2*T*W-2*T*(T-1)*b+2*T*g+6*kap+8*eta-2*T*eta*S ∧
    (2*W+T*b-3*eta*S)*L=d*(2*A-T+T*a*(1-2*V)+3*q*S)+
       2*T*W-2*T*(T-1)*b+2*T*g+6*kap+8*eta-2*T*eta*S := by
  rw [hb]
  constructor
  · linear_combination -2*hM + 6*hN + 2*T*hm
  · linear_combination -2*hM + 6*hN + 2*T*hm + 3*S*hn

theorem secondCounts (t y t₁ y₁ r p s r₁ p₁ s₁ h e k z z₁ c d I : ℤ)
    (hp : t=s+e*z-r) (hy : y=p-s-2*z)
    (hp₁ : t₁=s₁+e*z₁-r₁) (hy₁ : y₁=p₁-s₁-2*z₁)
    (ht : t₁=k*t-h*d) (hg : y₁=k*y-e+h*c-I) (hh : h=2-e) :
    s₁=p₁-k*p+k*(s+2*z)-2*z₁+e-h*c+I ∧
    r₁=p₁-k*p+k*(r+h*z)-h*z₁+e+h*(d-c)+I := by
  constructor
  · linear_combination hy₁ - hg - k*hy
  · linear_combination hy₁ - hg - k*hy + hp₁ - ht - k*hp + (z₁-k*z)*hh

theorem shifts (L d b m eta M S kap N q : ℝ)
    (hb : d*b= -L*m-2*(eta+M)) (hM : M=N*S+kap) (hn : 2*N=L*eta+q*d) :
    d*(b+q*S)= -L*(m+eta*S)-2*(eta+kap) ∧
    2*(N*b+q*M)= -L*(q*m-eta*b)-2*q*eta ∧
    d*(q*m-eta*b)=2*(N*(m+eta*S)+eta*(eta+kap)) := by
  constructor
  · linear_combination hb - 2*hM - S*hn
  constructor
  · linear_combination q*hb + b*hn
  · linear_combination -eta*hb + 2*eta*hM - m*hn

theorem shiftEight (l H h X b N M : ℤ)
    (hx : X=8) (hs : 2*h*(N*b-M)= -l*X+2*H) :
    h*(N*b-M)=H-4*l := by
  subst X
  linarith

theorem negativeCongruence (l H Y D Delta b : ℤ)
    (hh : H=4*l+3) (hd : D=4*l^2+5*l)
    (hm : 6*(l*b-3)= -2*(l+1)*(b-Delta)-l-2*(8-H*b)-3*D-8*H)
    (hy : D*Y=(16*l+8)*b+4*Delta-32+l*(l-2)) :
    l ∣ 12 := by
  subst H D
  have ha : -4*b=2*(l+1)*Delta-12*l^2-48*l-22 := by
    linear_combination hm
  refine ⟨(4*l+5)*Y-16*b-25*l-94+4*Delta, ?_⟩
  linear_combination -hy + 2*ha

theorem largeNegative (l : ℤ) (hl : 256 ≤ l) (hd : l ∣ 12) : False := by
  have h := Int.le_of_dvd (by decide : (0:ℤ)<12) hd
  omega

theorem exceptionalIdentity (L W T A M m N : ℝ)
    (hm : 3*M=(L-T)*W+T*((L+L+2*N)/2+T-1-m)+4-A*(L+2*N)) :
    3*M=L*(W+T-A)-T*W+T*(T-1)-T*m-(2*A-T)*N+4 := by
  linear_combination hm

theorem positiveNorm (L S M C : ℝ) (hl : 64 ≤ L) (hc : 1 ≤ C)
    (hs : S ≤ 6*C) (hm : 0 < M) (hu : M+L*C ≤ 3*(S+2)+8) : False := by
  nlinarith

theorem negativeNorm (L S m n M C T W K : ℝ)
    (hl : 64 ≤ L) (hc : 1 ≤ C) (hs : 2 ≤ S) (hs' : S ≤ 6*C)
    (hw : W ≤ C+1) (ht : T=1 ∨ T=2) (hk : 0 ≤ K) (hn : 1 ≤ n)
    (hm : M ≤ -n*S+1) (hu : m ≤ 2*S+2+n/2)
    (he : 3*M=L*C-T*W+T*(T-1)-T*m+K*n+4) : False := by
  have hkn := mul_nonneg hk (show 0≤n by linarith)
  have hlc : 64*C ≤ L*C := by nlinarith
  have hns : 2*n ≤ n*S := by nlinarith
  rcases ht with rfl|rfl <;> linarith

theorem zeroSlopePositive (S N K M m W : ℝ)
    (hs : 2 ≤ S) (hn : 1 ≤ N) (hk : 1 ≤ K) (hw : 0 ≤ W)
    (hm : N*S-1 ≤ M) (hu : S-N/2 ≤ m)
    (he : 3*M= -W-m-K*N+4) : False := by nlinarith

theorem zeroSlopeNegative (S n K M m W : ℝ)
    (hs : 2 ≤ S) (hn : 1 ≤ n) (hk : 1 ≤ K) (hw : W ≤ 1)
    (hm : M ≤ -n*S) (hu : m ≤ 2*S+2+n/2)
    (he : 3*M= -W-m+K*n+4) : False := by
  have hsn : S ≤ n*S := by nlinarith
  nlinarith

theorem affine (L W m M N T d A H h b X J : ℤ)
    (hm : 6*h*M=2*(L-T)*h*W+T*(h*(L+2*(T-1)+d)-2*m)-8*H-2*h*A*d)
    (hj : J=N*b-M) (hx : X=m+H*b) :
    (6*h*N-2*T*H)*b=2*(L-T)*h*W+T*(h*(L+2*(T-1))-2*X)-
      (2*A-T)*h*d-8*H+6*h*J := by
  linear_combination hm - 6*h*hj + 2*T*hx

noncomputable def poly (W M N T x : ℝ) :=
  x^4-T*x^3+(T-1-W)*x^2-M*x+N

theorem fourRoots (W M N T S : ℝ) (hw : 32*S ≤ 100*W)
    (ht : 1 ≤ T) (ht' : T ≤ 2) (hn : 1 ≤ N) (hm : S-2 ≤ M)
    (h : (65000 ≤ S ∧ N ≤ 10 ∧ M ≤ 10*S+1) ∨
         (4000000 ≤ S ∧ N ≤ 30 ∧ M ≤ 30*S+1)) :
    ∃ a b c d : ℝ, a < b ∧ b < 0 ∧ 0 < c ∧ c < 1 ∧ 1 < d ∧
       poly W M N T a = 0 ∧ poly W M N T b = 0 ∧ poly W M N T c = 0 ∧ poly W M N T d = 0 := by
  let f := poly W M N T
  have hf : Continuous f := by unfold f poly; fun_prop
  have hs : 65000 ≤ S := by rcases h with h|h <;> linarith
  have hn' : N ≤ 30 := by rcases h with h|h <;> linarith
  have h0 : 0 < f 0 := by unfold f poly; norm_num; linarith
  have h1 : f 1 < 0 := by unfold f poly; norm_num; linarith
  obtain ⟨u,hu,hu',hv⟩ : ∃ u : ℝ, -240 ≤ u ∧ u < 0 ∧ f u < 0 := by
    rcases h with h|h
    · refine ⟨-80,by norm_num,by norm_num,?_⟩
      unfold f poly
      norm_num
      linarith
    · refine ⟨-240,by norm_num,by norm_num,?_⟩
      unfold f poly
      norm_num
      linarith
  let R := W+M+1000
  have hr : 1000 ≤ R := by unfold R; linarith
  have hR : R^2 ≥ 1000*R := by nlinarith
  have hg : R^2-T*R+(T-1-W) ≥ M := by
    nlinarith [show R=W+M+1000 by rfl]
  have hi : R^2+T*R+(T-1-W) ≥ M := by nlinarith
  have hM : 0 ≤ M := by linarith
  have hx : 0 < f (-R) := by
    unfold f poly
    nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg R),mul_nonneg hM (show 0≤R by linarith)]
  have hy : 0 < f R := by
    unfold f poly
    nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg R),
      mul_nonneg hM (show 0≤R^2-R by linarith)]
  obtain ⟨a,ha,ea⟩ := intermediate_value_Ioo' (show -R ≤ u by linarith) hf.continuousOn ⟨hv,hx⟩
  obtain ⟨b,hb,eb⟩ := intermediate_value_Ioo (show u ≤ 0 by linarith) hf.continuousOn ⟨hv,h0⟩
  obtain ⟨c,hc,ec⟩ := intermediate_value_Ioo' (show (0:ℝ) ≤ 1 by norm_num) hf.continuousOn ⟨h1,h0⟩
  obtain ⟨d,hd,ed⟩ := intermediate_value_Ioo (show 1 ≤ R by linarith) hf.continuousOn ⟨h1,hy⟩
  exact ⟨a,b,c,d,lt_trans ha.2 hb.1,hb.2,hc.1,hc.2,hd.1,ea,eb,ec,ed⟩

theorem positiveProjection (L d r p W m eta T a V S : ℝ)
    (hl : L≠0) (hd : d≠0) (ha : a*S=1)
    (hm : 2*(m+eta*S)=a*(L+2*T-2*a+d*(1-2*V)))
    (hr : (L+2)*(L+2*(T-1)-d)=2*d*(r-p)+4*(W+m)) :
    let x:=1/L
    let u:=d/L
    a*x*(r-p)=a*((1+2*x)*(1+2*(T-1)*x)/u-(1+2*x))/2-
      2*x^2*(W*a-eta)/u-a^2*x*((1+(2*T-2*a)*x)/u+1-2*V) := by
  dsimp
  field_simp
  linear_combination -a*hr - 2*a*hm + 4*eta*ha

theorem cubicObstruction (a : ℝ) (ha : 0 < a)
    (hp : a^4-2*a^3-3*a^2+9*a-2=0)
    (hi : ∀ p q r s : ℚ, (p:ℝ)+q*a+r*a^2+s*a^3=0 → p=0 ∧ q=0 ∧ r=0 ∧ s=0) :
    False := by
  have hh : (a+2)*(a^3-4*a^2+5*a-1)=0 := by
    linear_combination hp
  have he := (mul_eq_zero.mp hh).resolve_left (show a+2≠0 by linarith)
  have hc := hi (-1) 5 (-4) 1 (by norm_num; linarith)
  norm_num at hc

theorem smallNorm (W M S : ℝ) (hs : 4000000 ≤ S)
    (hw : 3*W ≥ 4*S-15) (hm : M ≥ -S-2) (hsign : M ≤ -W-2) :
    False := by linarith

theorem negativeTwo (W M b S : ℝ) (hs : 4000000 ≤ S)
    (hm : M ≤ -2*S+1)
    (h : (M= -2*b+2 ∧ 5*W=8*b-15 ∧ M ≥ -10-W) ∨
      (M= -2*b ∧ W=2*b-1 ∧ W<2*S-1 ∧ M < -2*S)) :
    False := by
  rcases h with h | h <;> linarith

theorem shiftedBound (x a rho z : ℝ) (hx : 256*x ≤ 1)
    (hr : 0 ≤ rho) (hmin : 1 ≤ 6*(a+rho))
    (h : 4*z ≥ 2*a+6*rho-20*x) : 1 ≤ 20*z := by linarith

theorem adjacentCounts (q q₁ e K m : ℤ)
    (hq : 2 ≤ q) (hq₁ : -1 ≤ q₁)
    (he : e=0 ∨ e=1) (hx : (K=2 ∧ m=0) ∨ (K=3 ∧ 0≤m ∧ m≤2))
    (ha : 0 ≤ 1+m*q+K*(q₁-q))
    (hne : q₁ ≠ (1+e)*q)
    (hbad : q₁ < 2 ∨ (q < 3 ∧ q₁ < 3)) :
    (q₁=1 ∧ 2≤q ∧ q≤4) ∨ (e=1 ∧ q=2 ∧ q₁=2) := by
  have bound : q ≤ 1+3*q₁ ∨ 2*q ≤ 1+2*q₁ := by
    rcases hx with ⟨rfl,rfl⟩|⟨rfl,_,hm⟩
    · right
      linarith
    · left
      nlinarith
  rcases he with rfl|rfl <;> simp at hne <;> omega

end Letac.TripleCount
#print axioms Letac.TripleCount.firstProjection
#print axioms Letac.TripleCount.scalar
#print axioms Letac.TripleCount.secondCounts
#print axioms Letac.TripleCount.shifts
#print axioms Letac.TripleCount.shiftEight
#print axioms Letac.TripleCount.negativeCongruence
#print axioms Letac.TripleCount.largeNegative
#print axioms Letac.TripleCount.exceptionalIdentity
#print axioms Letac.TripleCount.positiveNorm
#print axioms Letac.TripleCount.negativeNorm
#print axioms Letac.TripleCount.zeroSlopePositive
#print axioms Letac.TripleCount.zeroSlopeNegative
#print axioms Letac.TripleCount.affine
#print axioms Letac.TripleCount.fourRoots
#print axioms Letac.TripleCount.positiveProjection
#print axioms Letac.TripleCount.cubicObstruction
#print axioms Letac.TripleCount.smallNorm
#print axioms Letac.TripleCount.negativeTwo
#print axioms Letac.TripleCount.shiftedBound
#print axioms Letac.TripleCount.adjacentCounts
