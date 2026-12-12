import IIS

namespace IIS

/-- A determinant with both horizontal steps even is even. -/
theorem parity {D E u v : ℤ} (hd : 2 ∣ D) (he : 2 ∣ E)
    (hl : -2 < E*u-D*v) (hh : E*u-D*v < 2) : E*u = D*v := by
  have h : 2 ∣ E*u-D*v := dvd_sub (dvd_mul_of_dvd_left he _) (dvd_mul_of_dvd_left hd _)
  omega

/-- Clearing denominators in the slope identity gives a bound in integers only. -/
theorem determinant {a p q r n K P Q R : ℤ}
    (ha : 0 < a) (hap : a ≤ p) (hpq : p < q) (hqr : q < r)
    (hd : 2 ∣ q-p) (he : 2 ∣ r-q)
    (hn : 0 ≤ n) (hn' : n < 4*a^2)
    (hp : 0 < p*P-n ∧ p*P-n ≤ 2*p-K)
    (hq : 0 < q*Q-n ∧ q*Q-n ≤ 2*q-K)
    (hr : 0 < r*R-n ∧ r*R-n ≤ 2*r-K)
    (small : (r-p)*(4*(q-p)*(r-q)+2*r-K) < 2*a) :
    (r-q)*(P-Q) = (q-p)*(Q-R) := by
  have pp : 0 < p := by omega
  have qp : 0 < q := by omega
  have rp : 0 < r := by omega
  have dd : 0 < q-p := by omega
  have ee : 0 < r-q := by omega
  have ff : 0 < r-p := by omega
  have tt : 0 < 2*r-K := by omega
  have hnq : n ≤ 4*(q*r) := by
    apply hn'.le.trans
    rw [pow_two]
    gcongr <;> omega
  have upper1 : (r-q)*(p*P-n)*q*r ≤ (r-q)*(2*r-K)*q*r := by
    gcongr (r-q)*?_ * q * r; omega
  have upper2 : (q-p)*(r*R-n)*p*q ≤ (q-p)*(2*r-K)*r*q := by
    gcongr (q-p)*?_ * ?_ * q <;> omega
  have lower : (r-p)*(q*Q-n)*p*r ≤ (r-p)*(2*r-K)*q*r := by
    gcongr (r-p)*?_ * ?_ * r; omega
  have main := mul_le_mul_of_nonneg_right hnq (show 0 ≤ (q-p)*(r-q)*(r-p) by positivity)
  have high := mul_lt_mul_of_pos_right small (show 0 < q*r by positivity)
  have aBound := mul_le_mul_of_nonneg_right hap (show 0 ≤ 2*q*r by positivity)
  have zero1 : 0 ≤ (r-q)*(p*P-n)*q*r := by have := hp.1; positivity
  have zero2 : 0 ≤ (q-p)*(r*R-n)*p*q := by have := hr.1; positivity
  have zero3 : 0 ≤ (r-p)*(q*Q-n)*p*r := by have := hq.1; positivity
  have zero4 : 0 ≤ n*((q-p)*(r-q)*(r-p)) := by positivity
  have zero5 : 0 ≤ 4*(q*r)*((q-p)*(r-q)*(r-p)) := by positivity
  have scale : 0 < p*q*r := by positivity
  apply parity hd he
  · apply lt_of_mul_lt_mul_right _ scale.le
    linarith only [high,aBound,lower,zero1,zero2,zero4,zero5]
  · apply lt_of_mul_lt_mul_right _ scale.le
    linarith only [high,aBound,upper1,upper2,main,zero3]

/-- Scaled quadratic interpolation for any three points on an affine quotient graph. -/
theorem interpolation {a b c A B C d m n : ℤ}
    (hb : d*(A-B)=m*(b-a)) (hc : d*(A-C)=m*(c-a)) :
    d*(c-a)*(b*B-n) = d*(c-b)*(a*A-n) + d*(b-a)*(c*C-n) +
        m*(b-a)*(c-b)*(c-a) := by
  linear_combination -b*(c-a)*hb + c*(b-a)*hc


theorem obstruct {a b c A B C d m n K : ℤ}
    (pa : 0 < a) (ab : a < b) (bc : b < c) (pd : 0 < d)
    (four : 4 ≤ A) (ta : 0 < a*A-n) (tb : b*B-n ≤ 2*b-K)
    (tc : 0 < c*C-n ∧ c*C-n ≤ 2*c-K)
    (hb : d*(A-B)=m*(b-a)) (hc : d*(A-C)=m*(c-a))
    (width : 2*c-K < 4*(c-a)) (bend : d*(2*b-K) < (b-a)*(c-b)) : False := by
  have ba : 0 < b-a := by omega
  have cb : 0 < c-b := by omega
  have ca : 0 < c-a := by omega
  have cp : 0 < c := by omega
  rcases le_or_gt m 0 with hm|hm
  · have h0 := mul_nonpos_of_nonpos_of_nonneg hm ca.le
    rw [← hc] at h0
    have hAC : A ≤ C := by
      by_contra! h
      exact (not_lt.mpr h0) (mul_pos pd (by omega))
    have h1 := mul_le_mul_of_nonneg_left hAC cp.le
    have h2 := mul_le_mul_of_nonneg_right four ca.le
    linarith [tc.2]
  · have h1 := mul_le_mul_of_nonneg_left tb (show 0 ≤ d*(c-a) by positivity)
    have h2 := mul_lt_mul_of_pos_right bend ca
    have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ m by omega)
      (show 0 ≤ (b-a)*(c-b)*(c-a) by positivity)
    have h4 : 0 < d*(c-b)*(a*A-n) := by positivity
    have h5 : 0 < d*(b-a)*(c*C-n) := by have := tc.1; positivity
    linarith only [h1,h2,h3,h4,h5,interpolation (n := n) hb hc]


theorem extend {a p q r A P Q R d m : ℤ} (pq : p < q)
    (lp : d*(A-P)=m*(p-a)) (lq : d*(A-Q)=m*(q-a))
    (step : (r-q)*(P-Q)=(q-p)*(Q-R)) : d*(A-R)=m*(r-a) := by
  apply mul_left_cancel₀ (show q-p ≠ 0 by omega)
  linear_combination (r-p)*lq - (r-q)*lp - d*step

/-- Odd eligible primes. -/
def Good (k p : ℕ) := p.Prime ∧ 2 < p ∧ k < 2*p ∧ p ≤ k

/-- A path with fixed initial edge (a,f). The step test only uses k and the primes. -/
inductive Path (k a f : ℕ) : ℕ → ℕ → Prop
| start : Path k a f a f
| step {p q r : ℕ} : Path k a f p q → a ≤ p → p < q → q < r →
    Good k p → Good k q → Good k r →
    ((r:ℤ)-p)*(4*((q:ℤ)-p)*((r:ℤ)-q)+2*r-k) < 2*a → Path k a f q r

def quotient (n p : ℕ) : ℤ := ((n / p : ℕ) : ℤ) + 1

private theorem gap_even {k p q : ℕ} (hp : Good k p) (hq : Good k q) :
    (2:ℤ) ∣ (q:ℤ)-p := by
  obtain ⟨i,hi⟩ := hp.1.odd_of_ne_two (ne_of_gt hp.2.1)
  obtain ⟨j,hj⟩ := hq.1.odd_of_ne_two (ne_of_gt hq.2.1)
  omega

def OnLine (n a f p : ℕ) : Prop :=
  ((f:ℤ)-a)*(quotient n a - quotient n p) =
    (quotient n a - quotient n f)*((p:ℤ)-a)

theorem path_line {k n a f p q : ℕ} (bad : ¬ Hit k n)
    (ha : 0 < a) (hn : (n:ℤ) < 4*(a:ℤ)^2) (path : Path k a f p q) :
    OnLine n a f p ∧ OnLine n a f q := by
  induction path with
  | start => constructor <;> unfold OnLine <;> ring
  | @step p q r _ ap pq qr hp hq hr small ih =>
    refine ⟨ih.2, extend (p := p) (q := q) (by omega) ih.1 ih.2 ?_⟩
    exact determinant (a := a) (K := k) (by omega) (by omega) (by omega) (by omega)
      (gap_even hp hq) (gap_even hq hr) (Int.natCast_nonneg n) hn
      (strip bad hp.1 hp.2.2.1 hp.2.2.2) (strip bad hq.1 hq.2.2.1 hq.2.2.2)
      (strip bad hr.1 hr.2.2.1 hr.2.2.2) small

/-- A finite certificate consisting only of primes and local gap inequalities
    excludes every counterexample at a fixed k. -/
structure Certificate (k a f b c : ℕ) : Prop where
  ga : Good k a
  gb : Good k b
  gc : Good k c
  af : a < f
  ab : a < b
  bc : b < c
  four : 3*a ≤ 2*k
  pathB : ∃ u, Path k a f u b
  pathC : ∃ v, Path k a f v c
  wide : 2*(c:ℤ)-k < 4*((c:ℤ)-a)
  bend : ((f:ℤ)-a)*(2*(b:ℤ)-k) < ((b:ℤ)-a)*((c:ℤ)-b)

theorem chain_hit {k n a f b c : ℕ} (cert : Certificate k a f b c)
    (hn : 2*k ≤ n) (hn' : n < k^2) : Hit k n := by
  by_contra bad
  obtain ⟨ga,gb,gc,af,ab,bc,four,⟨u,pb⟩,⟨v,pc⟩,wide,bend⟩ := cert
  have pa := ga.1.pos
  have lo := ga.2.2.1
  have n4 : (n:ℤ) < 4*(a:ℤ)^2 := by
    have h : n < (2*a)^2 := hn'.trans_le (by gcongr)
    have h' : (n:ℤ) < (2*(a:ℤ))^2 := by exact_mod_cast h
    linarith
  have h4 : 3 ≤ n/a := (Nat.le_div_iff_mul_le pa).mpr (by omega)
  exact obstruct (a := a) (b := b) (c := c) (n := n) (K := k)
    (A := quotient n a) (B := quotient n b) (C := quotient n c)
    (d := (f:ℤ)-a) (m := quotient n a - quotient n f)
    (by omega) (by omega) (by omega) (by omega) (by unfold quotient; omega)
    (strip bad ga.1 lo ga.2.2.2).1 (strip bad gb.1 gb.2.2.1 gb.2.2.2).2
    (strip bad gc.1 gc.2.2.1 gc.2.2.2)
    (path_line bad pa n4 pb).2 (path_line bad pa n4 pc).2 wide bend

#print axioms determinant
#print axioms interpolation
#print axioms chain_hit
end IIS

namespace IIS

/-- Local prime input, only required on the short interval starting at floor(k/2). -/
def Dense (x G : ℕ) : Prop :=
  ∀ y : ℕ, x ≤ y → y ≤ x+12*G → ∃ p : ℕ, p.Prime ∧ y < p ∧ p ≤ y+G

private theorem grow {k x G a f y : ℕ} (dense : Dense x G)
    (xk : 2*x ≤ k) (kx : k ≤ 2*x+1) (gx : 13*G ≤ x)
    (ax : x < a) (two : 2 ≤ x)
    (bound : 4*(G:ℤ)^3 + 26*(G:ℤ)^2 < x)
    (yy : y ≤ x+12*G) (p q : ℕ) (pa : a ≤ p) (pq : p < q)
    (qq : q ≤ y+G) (gap : q ≤ p+G) (pr : p.Prime) (qr : q.Prime)
    (path : Path k a f p q) :
    ∃ u b : ℕ, a ≤ u ∧ u < b ∧ y < b ∧ b ≤ y+G ∧ b ≤ u+G ∧
      u.Prime ∧ b.Prime ∧ Path k a f u b := by
  by_cases done : y < q
  · exact ⟨p,q,pa,pq,done,qq,gap,pr,qr,path⟩
  obtain ⟨r, rr, r1, r2⟩ := dense q (by omega) (by omega)
  have gp : Good k p := ⟨pr,by omega,by omega,by omega⟩
  have gq : Good k q := ⟨qr,by omega,by omega,by omega⟩
  have gr : Good k r := ⟨rr,by omega,by omega,by omega⟩
  have e1 : 0 < (q:ℤ)-p := by omega
  have e2 : 0 < (r:ℤ)-q := by omega
  have e3 : 0 < (r:ℤ)-p := by omega
  have hmul : 4*((q:ℤ)-p)*((r:ℤ)-q) ≤ 4*(G:ℤ)*G := by gcongr <;> omega
  have pos : 0 ≤ 4*((q:ℤ)-p)*((r:ℤ)-q) := by positivity
  have h1 : 0 ≤ 4*((q:ℤ)-p)*((r:ℤ)-q)+2*r-k := by omega
  have small : ((r:ℤ)-p)*(4*((q:ℤ)-p)*((r:ℤ)-q)+2*r-k) < 2*a := by
    calc
      _ ≤ 2*(G:ℤ)*(4*(G:ℤ)*G+26*G) := by gcongr ?_ * ?_ <;> omega
      _ < 2*a := by linarith only [bound,show (x:ℤ)<a by omega]
  exact grow dense xk kx gx ax two bound yy q r (by omega) r1 (by omega)
    r2 qr rr (.step path pa pq r1 gp gq gr small)
termination_by y+1-q
decreasing_by omega

/-- No primality tables are trusted here. The local gap hypothesis is explicit. -/
theorem local_gaps {k n G : ℕ} (hk : 239 ≤ k) (hn : 2*k ≤ n) (hn' : n < k^2)
    (hg : 0 < G) (bound : 4*G^3 + 26*G^2 < k/2)
    (dense : Dense (k/2) G) : Hit k n := by
  let x := k/2
  have xk : 2*x ≤ k := by dsimp [x]; omega
  have kx : k ≤ 2*x+1 := by dsimp [x]; omega
  have two : 2 ≤ x := by omega
  have gx : 13*G ≤ x := by
    have hG : G ≤ G^2 := by nlinarith
    change 4*G^3 + 26*G^2 < x at bound
    omega
  have hbound : 4*(G:ℤ)^3+26*(G:ℤ)^2 < (x:ℤ) := by exact_mod_cast bound
  obtain ⟨a,apr,ax,au⟩ := dense x le_rfl (by omega)
  obtain ⟨f,fpr,af,fu⟩ := dense a ax.le (by omega)
  obtain ⟨u,b,ua,ub,b1,b2,bg,upr,bpr,pb⟩ :=
    grow (a := a) (f := f) (y := x+6*G) dense xk kx gx ax two hbound
      (by omega) a f le_rfl af (by omega) fu apr fpr .start
  obtain ⟨v,c,_,_,c1,c2,_,_,cpr,pc⟩ :=
    grow (y := x+12*G) dense xk kx gx ax two hbound le_rfl
      u b ua ub (by omega) bg upr bpr pb
  have d : 0 < (f:ℤ)-a := by omega
  have t : 0 < 2*(b:ℤ)-k := by omega
  have bend : ((f:ℤ)-a)*(2*(b:ℤ)-k) < ((b:ℤ)-a)*((c:ℤ)-b) := by
    calc
      _ ≤ (G:ℤ)*(14*G) := by gcongr ?_ * ?_ <;> omega
      _ < (5*(G:ℤ))*(5*G) := by have : 0 < (G:ℤ) := by omega
                                nlinarith
      _ ≤ _ := by gcongr ?_ * ?_ <;> omega
  exact chain_hit (a := a) (f := f) (b := b) (c := c)
    ⟨⟨apr,by omega,by omega,by omega⟩, ⟨bpr,by omega,by omega,by omega⟩,
      ⟨cpr,by omega,by omega,by omega⟩, af, by omega, by omega, by omega,
      ⟨u,pb⟩, ⟨v,pc⟩, by omega, bend⟩ hn hn'

#print axioms local_gaps
end IIS
