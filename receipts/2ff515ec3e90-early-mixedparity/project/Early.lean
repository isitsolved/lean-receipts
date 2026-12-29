import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Letac.Early
set_option maxHeartbeats 1500000

theorem mixedParity (T m i v g k n : ℤ)
    (ht : T = 1 ∨ T = 2) (hk : 2*k = m*T+i)
    (hn : 4*n = m^2*T+2*m*i+4*v*g) :
    2 ∣ m ∧ 2 ∣ i := by
  have he : T*m^2 = 4*(m*k+v*g-n) := by
    linear_combination hn - 2*m*hk
  have hh : 2 ∣ m^2 := by
    rcases ht with h|h <;> subst T <;> omega
  have hm : 2 ∣ m := by
    by_contra h
    obtain ⟨j,hj⟩ : ∃ j : ℤ, m = 2*j+1 := ⟨m/2, by omega⟩
    have heq : m^2 = 4*(j*j+j)+1 := by rw [hj]; ring
    omega
  rcases ht with h|h <;> subst T <;> omega

theorem cubicRow (a y i j r s z p E G : ℝ)
    (h : i*a+j*(1-a)+r*y+s*(1-a*(1-a)-E*a-G*(1-a))+
         z*(1-2*a*(1-a)-y)+p*a*(1-a)+a*(1-a*(1-a)-E*a-G*(1-a)) = 1) :
    a^3 = 1-j-(1-G)*s-z+(-(1-G)-i+j+(1+E-G)*s+2*z-p)*a+
      (1+E-G+p-s-2*z)*a^2+(z-r)*y := by
  linear_combination h

theorem mixedRow (a y A B C d T l M N : ℝ)
    (h : a^3 = A+B*a+C*a^2+d*y)
    (m : a^4-T*a^3+l*a^2-M*a+N = 0) :
    d*(a*y) = (T-C)*A-N+((T-C)*B+M-A)*a+
      ((T-C)*C-B-l)*a^2+(T-C)*d*y := by
  linear_combination m + (T-C-a)*h

theorem traceElimination (T M A B C d U L : ℤ)
    (h : T-3*T*L+3*M = 4*A+T*B+(T-2*L)*C+d*U) :
    3*(M+T*B+(C-T)*L) = 4*A+4*T*B+(T+L)*C+d*U-T := by
  linear_combination h

theorem mixedDivisor (d B C V t u v k q : ℤ)
    (h : d*k+B*t+C*q = u+t*B+V*v+C*q+t*(t*d+V^2)) :
    d ∣ u+V*v+(d*t+V^2)*t := by
  exact ⟨k, by linear_combination -h⟩

theorem changedRow (a y A B C d V v t u E G : ℝ)
    (h : a^3=A+B*a+C*a^2+d*y) (k : a*y=u+v*a+t*a^2+V*y) :
    a*(1-a*(1-a)-E*a-G*(1-a))+a*(1-2*a*(1-a)-y)+(1-a)*y =
    (3*A-2*u)+(2-G+3*B-2*v)*a+(-3-E+G+3*C-2*t)*a^2+(3*d+1-2*V)*y := by
  linear_combination 3*h - 2*k

theorem smallRemainder (y r : ℤ) (h : y ∣ r) (hy : -y < r) (hr : r < y) : r = 0 := by
  obtain ⟨p,hp⟩ := h
  rcases lt_trichotomy p 0 with h|h|h
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ y by omega) (show p+1 ≤ 0 by omega)]
  · simp [hp,h]
  · nlinarith [mul_nonneg (show 0 ≤ y by omega) (show 0 ≤ p-1 by omega)]

theorem squareDivisor (V C t b A l M N d u v k : ℤ)
    (ht : d*t = V*C-b-l) (hv : d*v = V*b+M-A)
    (hu : d*u = V*A-N) (hk : u+V*v+(d*t+V^2)*t = d*k) :
    d^2 ∣ V^4-(C+V)*V^3+l*V^2-M*V+N := by
  refine ⟨t^2-k, ?_⟩
  linear_combination V^2*ht + V*hv + hu - d*hk

theorem firstGrowth (E n : ℤ)
    (he : 64 ≤ E) (hn : (E+20)*n ≥ 6*E^2-52*E-46) :
    39*E ≤ 10*n := by
  by_contra h
  have hh : 0 < (E+20)*(39*E-10*n) := mul_pos (by omega) (by omega)
  nlinarith [sq_nonneg (E-64)]

theorem normLower (E n m v N x : ℤ)
    (he : 64 ≤ E) (hv : -5-2*E ≤ v ∧ v ≤ 5-2*E)
    (hn : 39*E ≤ 10*n) (hm : 0 ≤ m ∧ m ≤ 2)
    (hN : N=n*x-v*(m-1)) (hp : 0 < N) : 9*E < 5*N := by
  have h : x ≤ 0 ∨ 1 ≤ x := by omega
  have g : n*x ≤ 0 ∨ n ≤ n*x := by
    rcases h with l|l
    · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos (by omega) l)
    · exact Or.inr (by nlinarith [mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ x-1 by omega)])
  have h' : x ≤ -1 ∨ 0 ≤ x := by omega
  have g' : n*x ≤ -n ∨ 0 ≤ n*x := by
    rcases h' with l|l
    · left
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ n by omega) (show x+1 ≤ 0 by omega)]
    · exact Or.inr (mul_nonneg (by omega) l)
  have hc : m=0 ∨ m=1 ∨ m=2 := by omega
  rcases hc with h0|h0|h0 <;> subst m <;> rcases g with h1|h1 <;> rcases g' with h2|h2 <;> linarith

theorem primaryOverflow (I a E : ℝ)
    (ha : 0 < a) (h : 4 < 5*(E*a)) (hi : 3*E < 2*I) : 1 < I*a := by
  linarith [mul_lt_mul_of_pos_right hi ha]

theorem secondaryGrowth (G r z : ℤ)
    (hg : 64 ≤ G) (hz : z ≤ G+1)
    (hr : (85*G-100)*G ≤ 100*(18+8*G+3*r)) :
    G^2 ≤ 6*(r-z) := by
  nlinarith [sq_nonneg (G-64)]

theorem secondaryCutoff (G n l m : ℤ)
    (hg : 2048 ≤ G) (hn : G^2 ≤ 6*n)
    (hl : -310 ≤ l ∧ l ≤ 310) (hm : -420 ≤ m ∧ m ≤ 420)
    (hd : n ∣ l*G+m) : l=0 := by
  have hp : 0 ≤ G := by omega
  have h1 : 310*G+420 < n := by nlinarith [sq_nonneg (G-2048)]
  have he := smallRemainder n (l*G+m) hd
    (by nlinarith [mul_nonneg (show 0 ≤ l+310 by omega) hp])
    (by nlinarith [mul_nonneg (show 0 ≤ 310-l by omega) hp])
  by_contra h
  have hh : l ≤ -1 ∨ 1 ≤ l := by omega
  rcases hh with h'|h'
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show l+1 ≤ 0 by omega) hp]
  · nlinarith [mul_nonneg (show 0 ≤ l-1 by omega) hp]

theorem polynomialDivisor (n t a b c j k l m H L : ℤ)
    (hf : n ∣ a*t^2+b*t+c) (hg : n ∣ j*t^3+k*t^2+l*t+m)
    (hH : H=l*a^2-k*b*a+j*(b^2-a*c))
    (hL : L=m*a^2-k*c*a+j*b*c) :
    n ∣ L^2*a-H*L*b+H^2*c := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  have he : H*t+L=n*(a^2*q-(a*j*t+a*k-j*b)*p) := by
    rw [hH,hL]
    linear_combination a^2*hq - (a*j*t+a*k-j*b)*hp
  refine ⟨H^2*p+(a*(L-H*t)-H*b)*(a^2*q-(a*j*t+a*k-j*b)*p), ?_⟩
  linear_combination H^2*hp + (a*(L-H*t)-H*b)*he

theorem lineDivisor (d w V M b l t r k : ℤ)
    (ht : V*(M-V)-b-l = d*t) :
    d ∣ (w*V-r*d)*(w*M-(w*V-r*d)) - w*(w*b-k*d+w*l) := by
  refine ⟨w^2*t+r*w*(2*V-M)-r^2*d+w*k, ?_⟩
  linear_combination w^2*ht

theorem affineSquare (d V M w x y T l N : ℤ)
    (h : d^2 ∣ V*M - V^4 + T*V^3 - l*V^2 - N) :
    let v := w*V-x*d
    let m := w*M-y*d
    d^2 ∣ w^2*v*m-v^4+T*w*v^3-l*w^2*v^2-w^4*N+
      d*(w^2*(v*y+m*x)-4*v^3*x+3*T*w*v^2*x-2*l*w^2*v*x) := by
  obtain ⟨p,hp⟩ := h
  dsimp only
  refine ⟨w^4*p-w^2*x*y+6*(w*V-x*d)^2*x^2+4*(w*V-x*d)*x^3*d+
     x^4*d^2-T*w*(3*(w*V-x*d)*x^2+x^3*d)+l*w^2*x^2, ?_⟩
  linear_combination w^4*hp

theorem changedCutoff (n m q : ℤ) (hn : 1024 ≤ n) (hm : m ≤ 4*n+16)
    (hq : n^2 ≤ 5*q) (hb : q ≤ 32*(m+18)) : False := by
  nlinarith [sq_nonneg (n-1024)]

theorem splitMass (t c u w : ℝ)
    (h : t^2 ≤ c ∨ t^2 ≤ u+w) :
    t^2 ≤ 2*c ∨ t^2 ≤ 2*u ∨ t^2 ≤ 2*w := by
  rcases h with h|h
  · left; nlinarith [sq_nonneg t]
  · by_cases hu : t^2 ≤ 2*u
    · exact Or.inr (Or.inl hu)
    · exact Or.inr (Or.inr (by linarith))

theorem thirdProjection (L H P D a b c u l h p d l₁ h₁ p₁ d₁ e X Y : ℝ)
    (h₀ : a+b=1)
    (h₃ : l*a+h*b+p*c+d*u+X=1)
    (h₄ : l₁*a+h₁*b+p₁*c+d₁*u+X+Y=1)
    (hl : L=1+e*(l-1)+3*(l₁-l)) (hh : H=1+e*(h-1)+3*(h₁-h))
    (hp : P=e*p+3*(p₁-p)) (hd : D=e*d+3*(d₁-d)) :
    L*a+H*b+P*c+D*u+e*X+3*Y=1 := by
  linear_combination a*hl+b*hh+c*hp+u*hd+(1-e)*h₀+(e-3)*h₃+3*h₄

theorem firstMoment (T A B E C M d U q L s z K l : ℤ)
    (ht : 3*M=d*U+4-(4-T)*q+T*E-T*L-2*l*C-T+3*T*l)
    (hk : K=T*L-d*U+(A-T)*s+(B-T)*z-(T-C)*l+M) :
    2*M=4-(4-T)*q+T*E-T-K+(A-T)*s+(B-T)*z+(2*T-C)*l := by
  linear_combination ht + hk

theorem normAtOne (V C b l M N d u v t A L E : ℤ)
    (hu : d*u=V*A-N) (hv : d*v=V*b+M-A)
    (ht : d*t=V*C-b-l) (ha : A+b+C=1+E-L) :
    1-(V+C)+l-M+N=(1-V)*(L-E)-d*(u+v+t) := by
  linear_combination hu+hv+ht-(1-V)*ha

theorem positiveNorm (r V X N j s z w : ℤ)
    (hr : 1 ≤ r) (hj : 0 ≤ j) (hs : 0 ≤ s)
    (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hm : j+s+z=1+6*X) (hd : z-w=3*(1-2*r-2*V))
    (hN : N=V+r*(1+X)) : 1 ≤ N := by
  have hx : 0 ≤ X := by omega
  have he : 1-r-V ≤ X := by omega
  nlinarith [mul_nonneg (show 0 ≤ r-1 by omega) hx]

theorem largePairCount (p z t p₁ : ℤ)
    (hp : 16 ≤ p) (hz : 1 ≤ z ∧ z ≤ 3)
    (ht : z*t ≤ -(p-3)*(p-5)+3*p+20)
    (hl : 3*(p-3)-4-2*t ≤ p₁) (hu : p₁ ≤ 2*p+20) : False := by
  have hh : z=1 ∨ z=2 ∨ z=3 := by omega
  rcases hh with h|h|h <;> subst z <;> nlinarith [sq_nonneg (p-16)]

theorem endCounts (i z r V D Q n m : ℤ)
    (hn : n=r-z) (hm : m=i+z-1)
    (hd : D=(1-V)*(i+z-1)-(z-r)*Q) :
    n*Q=(V-1)*m+D := by
  rw [hn,hm]
  linear_combination -hd

theorem shiftCollect (i r s z p i₁ r₁ s₁ z₁ p₁ T L H B U V α Q θ M K K₁ : ℤ)
    (hu : U=B-2*L)
    (hi : i₁+z₁=3*(i+z)-3+2*Q)
    (hr : z₁-r₁=3*(z-r)+1-2*V)
    (hp : p₁-s₁-2*z₁=3*(2+p-s-2*z)-4-2*θ+H)
    (hk : K=T*i+U*r+L*(p+2-T)+M)
    (hk₁ : K₁=T*i₁+U*r₁+L*(p₁+1-H+3*(1-T))+3*M+U-
        ((4-T)*α+T*Q-2*L*θ+V*U)) :
    K₁=3*K-3*T+T*Q-(4-T)*α+V*U+L*(s₁-3*s)+(B-T)*(z₁-3*z) := by
  linear_combination hk₁ - 3*hk + T*hi - U*hr + L*hp + (z₁-3*z)*hu

theorem shiftedBound (i r z i₁ T B V K K₁ D M m n q Q α : ℤ)
    (hn : n=r-z) (hm : m=i+z-1)
    (hq : (4-T)*q=4-3*K+2*T*i+2*B*r+(B-T)*z)
    (hQ : n*Q=(V-1)*m+D)
    (ha : n*α=V*(q-1)+D+M)
    (hc : K₁=3*K-3*T+T*Q-(4-T)*α+V*B+(B-T)*(3*i-3+2*Q-i₁)) :
    (B*r+(3*T-2*B)*i-3*K+2*B)*V=
      n*(3*K-3*T-K₁+(B-T)*(3*i-3-i₁))-(2*B-T)*m+(2*B-4)*D-(4-T)*M := by
  linear_combination n*hc + (2*B-T)*hQ - (4-T)*ha - V*hq +
    V*B*hn + V*(2*B-T)*hm

theorem zeroTraceCount (Q r j K : ℤ)
    (hr : 1 ≤ r) (hz : 0 ≤ 6*Q-8)
    (hw : 0 ≤ 6*Q+6*r+1-6*Q*r)
    (hm : r*Q=3*(K+j-1)) :
    r=1 ∧ 3 ≤ Q := by
  have hq : 2 ≤ Q := by omega
  by_cases h : r=1
  · rw [h] at hm
    omega
  have hr' : r < 3 := by
    nlinarith [mul_nonneg (show 0 ≤ Q-2 by omega) (show 0 ≤ r-1 by omega)]
  have hq' : Q < 3 := by
    nlinarith [mul_nonneg (show 0 ≤ r-2 by omega) (show 0 ≤ Q-1 by omega)]
  have hh : r=2 ∧ Q=2 := by omega
  rw [hh.1,hh.2] at hm
  omega

theorem highShift (s s₁ z₁ K K₁ V j p Q α : ℤ)
    (ha : α=K-p-1+V*(j+s-1)) (hv : V ≤ -1) (hj : 0 ≤ j) (hs : 1 ≤ s)
    (hs₁ : 0 ≤ s₁) (hz : 0 ≤ z₁) (hq : 3 ≤ Q)
    (hk : K₁=3*K-3+Q-3*α+s₁-3*s+z₁) : 3*p ≤ K₁ := by
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (show V+1 ≤ 0 by omega)
    (show 0 ≤ j+s-1 by omega)]


theorem coupledCounts (r Q e : ℤ)
    (hr : 1 ≤ r) (he : 0 ≤ e) (hf : e ≤ 2)
    (hl : 0 ≤ 6*Q-8-e) (hu : 0 ≤ 6*Q+6*r+1-6*Q*r+e*(r-1)) :
    2 ≤ Q ∧ (r=1 ∨ (r=2 ∧ Q=2)) := by
  have hq : 2 ≤ Q := by omega
  have hp := mul_nonneg (show 0 ≤ 2-e by omega) (show 0 ≤ r-1 by omega)
  have ht := mul_nonneg (show 0 ≤ Q-2 by omega) (show 0 ≤ r-1 by omega)
  have hr' : r ≤ 2 := by nlinarith
  rcases (show r=1 ∨ r=2 by omega) with h|h
  · omega
  · subst r
    have : Q ≤ 2 := by nlinarith
    omega

theorem fourthProjection (R₀ R₁ l k d V Q ac aw bu count : ℤ)
    (hc : R₀+ac=1) (hm : R₁+ac+aw+bu=1) (hb : bu=1-V-Q)
    (h : count+l*ac+k*aw+(k-d)*bu=1) :
    count=1+(R₀-1)*l+(R₁-R₀)*k+d*(1-V-Q) := by
  linear_combination h + (k-l)*hc - k*hm + d*hb

theorem fourthExclusion (z h e l : ℤ)
    (hz : 3 ≤ z) (hh : 1 ≤ h) (he : e ≤ 2) (hl : 0 ≤ l)
    (ht : 0 ≤ 1+e*(z-1)+3*((3-2*h)*(z-1)+2-z))
    (hf : h=1 → 0 ≤ 1-l-z) : False := by
  have h' : 2 ≤ h := by
    by_cases h1 : h=1
    · have := hf h1
      omega
    · omega
  nlinarith [mul_nonneg (show 0 ≤ h-2 by omega) (show 0 ≤ z-1 by omega),
    mul_nonneg (show 0 ≤ 2-e by omega) (show 0 ≤ z-1 by omega)]


theorem fourthQuadratic (V L H t Q n l k X : ℤ)
    (hx : X+2=l*(V-2*L+2)+k*(2*V-4*L+4-H+2*(t-2*Q))+n*(t-2*Q))
    (hl : 0 ≤ l) (hk : 0 ≤ k) (hv : 2*L ≤ V)
    (ha : 0 ≤ 2*V-4*L+4-H+2*(t-2*Q)) :
    n*(t-2*Q) ≤ X+2 := by
  nlinarith [mul_nonneg hl (show 0 ≤ V-2*L+2 by omega),mul_nonneg hk ha]

theorem quadraticTerm (n t Q V j p H z L D : ℤ)
    (ht : n*t=V^2-V+(j+V+p-(H+1)*z)-L-1)
    (hq : n*Q=(V-1)*(L-1)+D) :
    n*(t-2*Q)=V^2-2*(L-1)*V+j+p-(H+1)*z+L-3-2*D := by
  linear_combination ht - 2*hq

theorem twoCongruence (n t V K i U r z p j H : ℤ)
    (ht : n*t=V^2-V+(j+V+p-(H+1)*z)-(i+z)-1)
    (hv : 4*V=2-3*K+4*i+2*U*r-5*p-2*j+(2*H+U)*z) :
    2*n*t=2*V^2-4*V-3*K+2*i+2*U*r-3*p+(U-4)*z := by
  linear_combination 2*ht + hv

theorem lastDivisor (n t Q K i U r z p q α : ℤ)
    (hn : n=r-z) (hm : i+z=2)
    (ha : n*α=n*Q*(q-1)+K-2*i-U*r+p+2)
    (ht : 2*n*t=2*(n*Q)^2-4*(n*Q)-3*K+2*i+2*U*r-3*p+(U-4)*z) :
    n ∣ 2 := by
  refine ⟨2*n*Q^2-4*Q-2*t-3*α+3*Q*(q-1)-U, ?_⟩
  linear_combination ht + 3*ha + U*hn - 4*hm


theorem coupledProjection (n Q V m c q H α θ e N ρ : ℤ)
    (hq : q+(1+H)*m=e+2+V)
    (hQ : n*Q=(V-1)*m-c)
    (ha : n*α=V*(q-1)+N)
    (ht : n*θ=V^2+q-m)
    (hr : ρ=N+m-2-(1+H)*c) :
    n*(α-θ+(1+H)*Q)=(V-1)*e+ρ := by
  linear_combination ha - ht + (1+H)*hQ + (V-1)*hq - hr

theorem fourthIntegerBound (n V e ρ m H φ l k : ℤ)
    (hn : H+2 < n) (hm : m+1 < n) (he : e ≤ 0)
    (hr : 1 ≤ ρ) (hr' : ρ ≤ m+1)
    (hl : 0 ≤ l) (hk : 0 ≤ k)
    (hp : n*φ=(V-1)*e+ρ)
    (hc : 0 ≤ H+2+l*e+k*(2*e+1+2*φ)+n*φ) :
    V ≤ m+2 := by
  have hn' : 0 < n := by omega
  have hf : 0 ≤ φ := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hl he,
      mul_nonpos_of_nonneg_of_nonpos hk (show 2*e+1+2*φ ≤ 0 by omega),
      mul_nonpos_of_nonneg_of_nonpos hn'.le (show φ+1 ≤ 0 by omega)]
  have he' : e ≤ -1 := by
    by_contra! h
    have hz : e=0 := by omega
    subst e
    by_cases hφ : φ=0
    · subst φ
      simp at hp
      omega
    · nlinarith [mul_nonneg hn'.le (show 0 ≤ φ-1 by omega)]
  by_contra! h
  nlinarith [mul_nonneg hn'.le hf,
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ V-1 by omega) (show e+1 ≤ 0 by omega)]

theorem positiveQuotient (n m Q V c : ℤ)
    (hn : 0 < n) (hm : 0 ≤ m) (hh : 1 ≤ Q)
    (hv : V ≤ m+2) (hq : n*Q=(V-1)*m-c) :
    n+c ≤ m*(m+1) := by
  nlinarith [mul_nonneg hn.le (show 0 ≤ Q-1 by omega),mul_le_mul_of_nonneg_right hv hm]

theorem oneResidue (n m V v q q₀ N N₀ c θ α Q : ℤ)
    (hv : V=v-2*n) (hq : q=q₀-2*n) (hN : N=N₀+n-c)
    (ht : n*θ=V^2+q-m) (ha : n*α=V*(q-1)+N)
    (hQ : n*Q=(V-1)*m-c) :
    n ∣ v^2+q₀-m ∧ n ∣ v*(q₀-1)+N₀-(v-1)*m := by
  rw [hv,hq] at ht
  rw [hv,hq,hN] at ha
  rw [hv] at hQ
  constructor
  · refine ⟨θ+4*v-4*n+2, ?_⟩
    linear_combination -ht
  · refine ⟨α-Q+2*v+2*q₀-4*n-3-2*m, ?_⟩
    linear_combination hQ - ha


theorem thirdInequalities (m n Q V : ℤ)
    (hl : 0 ≤ 1+3*(3*m-1+2*Q-m))
    (hr : 0 ≤ 1+3*(3*m-1+2*Q+3*n-1+2*V-(m+n))) :
    1 ≤ m+Q ∧ 1 ≤ m+n+Q+V := by
  omega

theorem smallBNegative (m r z Q V D : ℤ)
    (hz : 1 ≤ z) (hr : 0 ≤ r) (hn : r < z) (hm : z ≤ m)
    (hq : 1 ≤ m+Q) (hd : -r-4 < D) (hv : m+z-3 ≤ V)
    (h : (r-z)*Q=(V-1)*m+D) :
    m ≤ 4 ∧ V ≤ 4 := by
  have hc := mul_nonpos_of_nonpos_of_nonneg (show r-z ≤ 0 by omega)
    (show 0 ≤ m+Q-1 by omega)
  constructor
  · by_contra! h'
    nlinarith [mul_le_mul_of_nonneg_right hv (show 0 ≤ m by omega),
      mul_nonneg (show 0 ≤ m-5 by omega) (show 0 ≤ m+1 by omega),
      mul_nonneg (show 0 ≤ m-2 by omega) hr]
  · have hm' : m ≤ 4 := by
      by_contra! h'
      nlinarith [mul_le_mul_of_nonneg_right hv (show 0 ≤ m by omega),
        mul_nonneg (show 0 ≤ m-5 by omega) (show 0 ≤ m+1 by omega),
        mul_nonneg (show 0 ≤ m-2 by omega) hr]
    by_contra! h'
    have hh : m=1 ∨ m=2 ∨ m=3 ∨ m=4 := by omega
    rcases hh with hh|hh|hh|hh <;> subst m <;> nlinarith

theorem smallBTrace (T A B i r s z p j G H V K M U q : ℤ)
    (hm : M=K-T*i-U*r+A*(V-s-2*z))
    (hv : V=T-1+G-p+s+2*z)
    (hj : q=j+(1-G)*s+(1-H)*z)
    (hq : (4-T)*q=4-T-K+(A-T)*s+(B-T)*z+(T+V)*A-2*M) :
    2*U*r=3*K-2*T*i-4+T+(4-T)*j+(4-2*A-(4-T)*G)*s+
      (4-B-2*A-(4-T)*H)*z-A*(1+p-G) := by
  linear_combination -hq + 2*hm + (4-T)*hj + A*hv


theorem shiftedSmallB (i r s z p i₁ r₁ s₁ z₁ p₁ T A G H B U V α Q θ M K K₁ : ℤ)
    (hu : U=B-2*A)
    (hi : i₁+s₁+z₁=3*(i+s+z)-1+2*Q)
    (hr : z₁-r₁=3*(z-r)+1-2*V)
    (hp : p₁-s₁-2*z₁=3*(1-G+p-s-2*z)-3+G-2*θ+H)
    (hk : K=T*i+U*r+A*(p+1-T-G)+M)
    (hk₁ : K₁=T*i₁+U*r₁+A*(p₁-G-H+3*(1-T))+3*M+U-
        ((4-T)*α+T*Q-2*A*θ+V*U)) :
    K₁=3*K-T+(A-T)*(3*i-1-i₁)+(2*A-T)*Q+(B-A)*(z₁-3*z)+V*U-(4-T)*α := by
  linear_combination hk₁ - 3*hk + A*hi - U*hr + A*hp + (z₁-3*z)*hu

theorem collectedSmallB (T A B i s z m n V K M D q Q α : ℤ)
    (hm : m=i+s+z)
    (hM : M=K-T*i+(2*A-B)*n+A*V-A*s-B*z)
    (hq : (4-T)*q=4-T-K+(A-T)*s+(B-T)*z+(T+V)*A-2*M)
    (hQ : n*Q=(V-1)*m+D)
    (ha : n*α=V*(q-1)+D+M-A) :
    n*((2*A-T)*Q+V*(B-2*A)-(4-T)*α)=
      (V-4+T)*M+V*(2*K-A*T+2*(A-T)*i+2*(A-B)*z)+(4-T)*A-(2*A-T)*m+(2*A-4)*D := by
  linear_combination (2*A-T)*hQ - (4-T)*ha - V*hq + V*hM + (2*A-T)*V*hm

theorem splitShift (n s z m V : ℤ) (hn : 1 ≤ n) (hm : 25 ≤ m)
    (hv : V < 2*m+16) (hw : 64 ≤ V)
    (hs : m ≤ 1+s+z)
    (hb : 3*n*(s+2*z) ≤ 17*n+(6-3*z)*V+2*m+10)
    (hz : 0 ≤ z) : n ≤ 15 ∧ z ≤ 2 := by
  have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ n by omega)
  constructor
  · by_contra! h'
    nlinarith [mul_nonneg (show 0 ≤ n-16 by omega) (show 0 ≤ 3*m-20 by omega),
      mul_nonneg hz (show 0 ≤ V by omega),mul_nonneg (show 0 ≤ n by omega) hz]
  · by_contra! h'
    nlinarith [mul_nonneg (show 0 ≤ z-3 by omega) (show 0 ≤ V by omega),
      mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ 3*m-20 by omega),mul_nonneg (show 0 ≤ n by omega) hz]


theorem projectedTheta (T A V C n t b₀ m M U : ℤ)
    (hc : C=T-V) (ht : n*t=b₀+T+A-1-V*C)
    (hm : 3*M= -n*U-4*m+T*b₀+(T-2*A)*C-T+3*T*A) :
    T*n*t=T*V^2-(T^2-T+2*A)*V+3*M+n*U+4*m := by
  rw [hc] at ht hm
  linear_combination T*ht - hm

theorem cubicResidue (T A V C n t b₀ m M U β : ℤ)
    (hT : T=1 ∨ T=2) (hc : C=T-V)
    (ht : n*t=b₀+T+A-1-V*C) (hb : n*β= -V*b₀-M-m)
    (hm : 3*M= -n*U-4*m+T*b₀+(T-2*A)*C-T+3*T*A) :
    n ∣ 3*V^3-2*T*V^2+(T+A-1)*V+m := by
  have hh := projectedTheta T A V C n t b₀ m M U hc ht hm
  refine ⟨3*(β+V*t)+T*t-U, ?_⟩
  rw [hc] at ht
  rcases hT with h|h <;> subst T <;> linear_combination -3*hb - 3*V*ht - hh

theorem firstPrimaryProjection (n I i j p r z V N M α β b₀ : ℤ)
    (hn : n=r-z) (hb : b₀= -i+I*r+j+2*z-p)
    (ha : n*α=V*(j+z-1)+N) (hc : n*β= -V*b₀-M-(j+z-1)) :
    n*((I+2)*α+β+I*V)=
      V*(i+p+(I+1)*j-I-2)+(I+2)*N-M-(j+z-1) := by
  linear_combination (I+2)*ha + hc + I*V*hn - V*hb

theorem tripleTraceBound (n e E V I φ ρ : ℤ)
    (hn : 0 < n) (he : e ≤ -1) (hE : 0 ≤ E) (hv : 0 < V)
    (hr : ρ ≤ 0) (hp : n*φ=V*e+ρ)
    (ht : 0 ≤ I+2+E*e+3*(2*e-1+2*φ)) :
    6*V ≤ n*(I+2) := by
  have h : 0 ≤ I+2+6*φ := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hE (show e ≤ 0 by omega)]
  nlinarith [mul_nonneg hn.le h, mul_nonpos_of_nonneg_of_nonpos hv.le (show e+1 ≤ 0 by omega)]


theorem repeatedTrace (T E A B K M p s z j V m : ℤ)
    (hm : m=j+s+z-1)
    (hv : V=T-1-E-p+s+2*z)
    (h : 2*M=T*E-K-(4-T)*m+(A-T)*s+(B-T)*z+(T+V)*(A-T*E)) :
    2*M=T*E-K+(4-T)*(1-j)+(2*A-T*E-4)*s+(2*T-1-E)*(A-T*E)+
       (B-4+2*(A-T*E))*z-(A-T*E)*p := by
  linear_combination h - (4-T)*hm + (A-T*E)*hv

theorem repeatedTriple (m n α V P P₁ p s j E I θ : ℤ)
    (hP : P=p-s-2*(m+1-j-s))
    (hQ : P₁=3*P+2*E+I-2*θ)
    (ha : 0 ≤ 1+3*(3*m+1+2*α-(m+1)))
    (hb : 0 ≤ 1+3*(3*m+1+2*α+3*n-1+2*V-(m+1+n)))
    (hc : 0 ≤ 3*(P₁-P)+2*(1+3*(3*m+1+2*α-(m+1)))) :
    0 ≤ m+α ∧ 1 ≤ m+n+α+V ∧ 2*(θ-2*α) ≤ 2*(p+s+2*j+E-2)+I := by
  omega

theorem reverseCount (m d V α N : ℤ)
    (hd : 0 < d) (ha : 1 ≤ m+α+V)
    (hn : -d*α=V*(m+d)+N) :
    m*V ≤ (m-1)*d-N := by
  nlinarith [mul_nonneg hd.le (show 0 ≤ m+α+V-1 by omega)]

theorem reverseTrace (S M V d m C L A B s r N δ : ℝ)
    (hs : 0 < S)
    (ht : 2*M=C-L*V-(4-A)*s-(4-B)*(r+d))
    (hn : N*S=M-δ)
    (hc : m*V ≤ (m-1)*d-N) :
    (2*S*m-L)*V ≤ (2*S*(m-1)+4-B)*d+(4-A)*s+(4-B)*r-C+2*δ := by
  nlinarith [mul_le_mul_of_nonneg_left hc hs.le]


theorem emptyProduct (n α h N : ℤ)
    (hn : 1 ≤ n) (ha : 1 ≤ α) (he : n*α=h+N)
    (hc : h+2 ≤ n+α) (hs : N < h) : n=1 ∨ α=1 := by
  by_contra! h'
  nlinarith [mul_nonneg (show 0 ≤ n-2 by omega) (show 0 ≤ α-2 by omega)]

theorem emptyDelta (T I n h K U M C L θ i Δ : ℤ)
    (hi : M=K-T*i+(T*I-U)*n+L*h)
    (hm : 2*M=C+L*h)
    (ht : T*n*θ=T*h^2+(T^2-T-2*L)*h+3*M+n*U-4)
    (hd : Δ=2*(h+T-1)+I-2*θ) :
    2*T*n*Δ=4*T*(n-h)*(h+T-1)+2*T*i-2*U*n+L*h-5*C-2*K+16 := by
  linear_combination 2*T*n*hd - 4*ht - 2*hi - 5*hm

theorem emptyInteger (I n i p V N M β : ℤ)
    (ha : n= -V+N)
    (hb : n*β= -V*(-1-i+I*n-p)-M+1) :
    n ∣ N*(i+p+1)-M+1 := by
  refine ⟨β+I*V+i+p+1, ?_⟩
  linear_combination -hb - (i+p+1)*ha

theorem fourthCoefficient (α β θ V I : ℤ)
    (g : ℤ → ℤ → ℤ → ℤ → ℤ)
    (hg : ∀ a b c u, g a b c u = -c) :
    g (-α) (-(β+I*V)) (I-θ) (1-V)=θ-I := by
  rw [hg]
  ring

theorem fourthCost (n h E A I i p N Δ θ K C L U : ℤ)
    (hc : C=2*A-2*E+2-K) (hn : n=h+N)
    (hi : 4*n*I=2*U*n-L*h+C-2*K+4*i)
    (hd : 4*n*Δ=8*(n-h)*(h+1)+4*i-2*U*n+L*h-5*C-2*K+16)
    (ht : Δ=2*(E+p)+I-2*θ) :
    n*(θ-I-p)-p=n*E-N*(h+1)-i-p+A-E-1 := by
  apply mul_left_cancel₀ (show (8:ℤ) ≠ 0 by decide)
  linear_combination -hi - hd - 8*(h+1)*hn + 4*hc + 4*n*ht

theorem fourthCostRewrite (n h E A i p N K k P : ℤ)
    (hp : p=h+1-E) (hn : n=h+N)
    (hk : 2*N*(i+p+1)=(2*E-A)*h+2*A-2*E-K+2*n*k)
    (he : P=n*E-N*(h+1)-i-p+A-E-1) :
    2*P=A*h+2*N*(i+1)-2*n*k-2*(i+p)+K-2 := by
  linear_combination 2*he + 2*E*hn - hk + 2*N*hp

theorem fourthBudget (J n k k₄ e q N : ℤ)
    (hN : 0 < N) (hk : k ≤ 0) (hq : 0 ≤ q)
    (he : -10*N*e ≤ 11*N-10*n*k)
    (hc : 0 ≤ J-n-k₄-e*q+k*(n+2*k₄))
    (hl : n*q ≤ N*(n+2*k₄)) :
    10*k₄ ≤ 10*(J-n)+11*q := by
  apply le_of_mul_le_mul_left _ hN
  nlinarith [mul_nonneg hN.le hc, mul_le_mul_of_nonneg_right he hq,
      mul_le_mul_of_nonpos_left hl hk]

theorem fourthBudgetCost (J n k₄ q p P Δ : ℤ)
    (hd : 0 ≤ Δ) (hq : 0 ≤ q)
    (hh : 11*Δ ≤ 10*(p-2))
    (hl : P+(p-2)*q ≤ k₄*Δ)
    (hu : 10*k₄ ≤ 10*(J-n)+11*q) :
    P ≤ (J-n)*Δ := by
  nlinarith [mul_le_mul_of_nonneg_right hu hd, mul_le_mul_of_nonneg_right hh hq]

theorem quotientResidue (V T l M N n b k m α : ℤ)
    (hn : 0 < n)
    (hp : n^2*b=V^4-T*V^3+l*V^2-M*V+N)
    (hk : n*k=V^3-T*V^2+l*V-M-m)
    (ha : n*α=V*m+N) :
    n*b=V*k+α := by
  apply mul_left_cancel₀ hn.ne'
  linear_combination hp - V*hk - ha

theorem roundingDivisor (V T N n b k m α : ℤ)
    (hk : n*b=V*k+α)
    (ha : n*α=V*m+N) :
    V ∣ b*(2*N+T*V)-2*(α-V)^2 := by
  refine ⟨2*α*k-2*b*m+b*T+4*α-2*V, ?_⟩
  linear_combination 2*α*hk - 2*b*ha

theorem lastTrace (V T A B E L K M N U Z n m s z Q α : ℤ)
    (hz : T*(Z-E)=K-U*n-M-L*V-T*E-(A-T)*s-(B-T)*z)
    (hq : n*Q=(V-1)*(Z-E)+N-M-L)
    (ha : n*α=V*m+N)
    (hl : L=T*E-A)
    (hm : 2*M=T*E-K-(4-T)*m+(A-T)*s+(B-T)*z-(T+V)*L) :
    n*(T*Q-(4-T)*α+V*U)=n*U+(V-T+1)*M+
      V*((T-1)*L+2*(K-A)-2*(A-T)*s-2*(B-T)*z)-
      T*L+T*E-K+(2*T-4)*N+(A-T)*s+(B-T)*z := by
  linear_combination T*hq + (V-1)*hz - (4-T)*ha - V*hm + 2*V*hl

theorem lastShift (V T A B K E L M N U m n s z j s₁ z₁ j₁ K₁ α Q : ℤ)
    (hu : U=B+2*L) (hl : L=T*E-A) (hm : m=j+s+z-1)
    (hj : s₁+z₁+j₁=3*m+1+2*α)
    (ha : n*α=V*m+N)
    (hk : K₁=3*K-T*(1+2*E)+T*Q-(4-T)*α+V*U+(A-T)*(s₁-3*s)+(B-T)*(z₁-3*z))
    (hf : n*(T*Q-(4-T)*α+V*U)=n*U+(V-T+1)*M+
      V*((T-1)*L+2*(K-A)-2*(A-T)*s-2*(B-T)*z)-
      T*L+T*E-K+(2*T-4)*N+(A-T)*s+(B-T)*z) :
    n*(K₁-3*K+T-B+2*A-(A-T)*(3*j-j₁-2))=
      (V-T+1)*M+V*((T-1)*L+2*(K-A)+2*(A-T)*(j-1))-
      T*L+T*E-K+(2*A-4)*N+(A-T)*(m+1-j)+
      (B-A)*(n*(z₁-3*z)-(2*V-1)*z) := by
  linear_combination n*hk + hf + n*hu + 2*n*hl + n*(A-T)*hj +
    2*(A-T)*ha + (A-T)*(3*n+2*V-1)*hm

theorem lastChange (V T L E U m n p j z z₁ j₁ p₁ θ α I M N : ℤ)
    (ht : T*n*θ=T*V^2-(T^2-T-2*L)*V+3*M+n*U+4*m)
    (ha : n*α=V*m+N)
    (hv : V=T-E-p+m-j+z)
    (hz : z₁-3*z=p₁-3*p-2*α-3*j+j₁+2-2*E-I+2*θ) :
    T*(n*(z₁-3*z)-(2*V-1)*z)=
    n*(T*(p₁-3*p-3*j+j₁+2-2*E-I)+2*U)+
    2*V*(T-T*E-T*p-T*j+2*L)+6*M+8*m-2*T*N+T*z := by
  linear_combination T*n*hz + 2*ht - 2*T*ha + 2*T*V*hv


end Letac.Early
#print axioms Letac.Early.mixedParity
#print axioms Letac.Early.cubicRow
#print axioms Letac.Early.mixedRow
#print axioms Letac.Early.traceElimination
#print axioms Letac.Early.mixedDivisor
#print axioms Letac.Early.changedRow
#print axioms Letac.Early.smallRemainder
#print axioms Letac.Early.squareDivisor
#print axioms Letac.Early.firstGrowth
#print axioms Letac.Early.normLower
#print axioms Letac.Early.primaryOverflow
#print axioms Letac.Early.secondaryGrowth
#print axioms Letac.Early.secondaryCutoff
#print axioms Letac.Early.polynomialDivisor
#print axioms Letac.Early.lineDivisor
#print axioms Letac.Early.affineSquare
#print axioms Letac.Early.changedCutoff
#print axioms Letac.Early.splitMass
#print axioms Letac.Early.thirdProjection
#print axioms Letac.Early.firstMoment
#print axioms Letac.Early.normAtOne
#print axioms Letac.Early.positiveNorm
#print axioms Letac.Early.largePairCount
#print axioms Letac.Early.endCounts
#print axioms Letac.Early.shiftCollect
#print axioms Letac.Early.shiftedBound
#print axioms Letac.Early.zeroTraceCount
#print axioms Letac.Early.highShift
#print axioms Letac.Early.coupledCounts
#print axioms Letac.Early.fourthProjection
#print axioms Letac.Early.fourthExclusion
#print axioms Letac.Early.fourthQuadratic
#print axioms Letac.Early.quadraticTerm
#print axioms Letac.Early.twoCongruence
#print axioms Letac.Early.lastDivisor
#print axioms Letac.Early.coupledProjection
#print axioms Letac.Early.fourthIntegerBound
#print axioms Letac.Early.positiveQuotient
#print axioms Letac.Early.oneResidue
#print axioms Letac.Early.thirdInequalities
#print axioms Letac.Early.smallBNegative
#print axioms Letac.Early.smallBTrace
#print axioms Letac.Early.shiftedSmallB
#print axioms Letac.Early.collectedSmallB
#print axioms Letac.Early.splitShift
#print axioms Letac.Early.projectedTheta
#print axioms Letac.Early.cubicResidue
#print axioms Letac.Early.firstPrimaryProjection
#print axioms Letac.Early.tripleTraceBound
#print axioms Letac.Early.repeatedTrace
#print axioms Letac.Early.repeatedTriple
#print axioms Letac.Early.reverseCount
#print axioms Letac.Early.reverseTrace
#print axioms Letac.Early.emptyProduct
#print axioms Letac.Early.emptyDelta
#print axioms Letac.Early.emptyInteger
#print axioms Letac.Early.fourthCoefficient
#print axioms Letac.Early.fourthCost
#print axioms Letac.Early.fourthCostRewrite
#print axioms Letac.Early.fourthBudget
#print axioms Letac.Early.fourthBudgetCost
#print axioms Letac.Early.quotientResidue
#print axioms Letac.Early.roundingDivisor
#print axioms Letac.Early.lastTrace
#print axioms Letac.Early.lastShift
#print axioms Letac.Early.lastChange
