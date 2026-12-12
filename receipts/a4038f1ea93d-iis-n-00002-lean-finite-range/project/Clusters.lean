import Geometry

namespace IIS

/-- A determinant between two distant short edges cannot be either nonzero
    (by parity and a size bound) or zero (by the different heights). -/
theorem two_edges {x H d e A B u v n : ℤ}
    (hx : 0 < x) (hh : 0 < H) (hd : 0 < d) (he : 0 < e)
    (ed : 2 ∣ d) (ee : 2 ∣ e)
    (hu : 1 ≤ u) (hv : 2 ≤ v) (hv' : v ≤ 4*e)
    (ha : x^2 ≤ A)
    (g1 : 10*x*H ≤ B-A) (g2 : B-A ≤ 15*x*H)
    (ea : -(21*x*H) ≤ 10*(A*u-n*d) ∧ 10*(A*u-n*d) ≤ 21*x*H)
    (eb : -(15*x*H) ≤ B*v-n*e ∧ B*v-n*e ≤ 15*x*H)
    (tight : H*(3*e+15*d+60*d*e) < 2*x) : False := by
  have xp : 0 < x*H := by positivity
  have ap : 0 < A := by nlinarith
  have gb : 0 < B-A := by linarith
  have a1 := mul_le_mul_of_nonneg_left ea.1 he.le
  have a2 := mul_le_mul_of_nonneg_left ea.2 he.le
  have b1 := mul_le_mul_of_nonneg_left eb.1 hd.le
  have b2 := mul_le_mul_of_nonneg_left eb.2 hd.le
  have vp : 0 < v := by omega
  have pos : 0 < d*(B-A)*v := by positivity
  have top : d*(B-A)*v ≤ d*(15*x*H)*(4*e) := by gcongr d*?_ * ?_
  have narrow := mul_lt_mul_of_pos_left tight hx
  have pe : 0 < x*H*e := by positivity
  have pq : 0 < x*H*d*e := by positivity
  have eq : e*u = d*v := by
    apply parity ed ee
    · apply lt_of_mul_lt_mul_left _ ap.le
      linarith only [a1,b2,ha,narrow,pos,pe,pq]
    · apply lt_of_mul_lt_mul_left _ ap.le
      linarith only [a2,b1,ha,narrow,top,pe]
  have lhs := mul_le_mul_of_nonneg_right g1 (show 0 ≤ d*v by positivity)
  have rhs1 := mul_le_mul_of_nonneg_left hu pe.le
  have rhs2 := mul_le_mul_of_nonneg_left hv (show 0 ≤ x*H*d by positivity)
  have eqa := congrArg (fun z => A*z) eq
  have eqh := congrArg (fun z => x*H*z) eq
  linarith only [lhs,rhs1,rhs2,eqa,eqh,a1,b2,pe]

/-- Control an edge using just the two integer strip inequalities. -/
theorem edge_error {p q P Q n T : ℤ} (hp : 0 < p) (pq : p < q)
    (tp : 0 < p*P-n ∧ p*P-n ≤ T) (tq : 0 < q*Q-n ∧ q*Q-n ≤ T) :
    -(q*T) ≤ p*q*(P-Q)-n*(q-p) ∧ p*q*(P-Q)-n*(q-p) ≤ q*T := by
  have hq : 0 < q := by omega
  have ht : 0 < T := by omega
  have a := mul_le_mul_of_nonneg_left tp.2 hq.le
  have b := mul_le_mul_of_nonneg_left tq.2 hp.le
  have c := mul_pos hp tq.1
  have d := mul_pos hq tp.1
  have s := mul_lt_mul_of_pos_right pq ht
  constructor <;> linarith only [a,b,c,d,s]


structure Windows (k x H p q r s t : ℕ) : Prop where
  half : x = k/2
  hpos : 0 < H
  small : 100*H ≤ x
  gp : Good k p
  gq : Good k q
  gr : Good k r
  gs : Good k s
  gt : Good k t
  p1 : x < p
  pq : p < q
  q2 : q ≤ x+H
  r1 : x+6*H < r
  rs : r < s
  st : s < t
  t2 : t ≤ x+7*H
  tight : H*(3*((t:ℤ)-r)+15*((q:ℤ)-p)+60*((q:ℤ)-p)*((t:ℤ)-r)) < 2*x

private theorem jump {k n x H p q : ℕ} (bad : ¬ Hit k n) (half : x = k/2)
    (sm : 100*H ≤ x) (hi : 15*(x:ℤ)*H < n)
    (gp : Good k p) (gq : Good k q) (pq : p < q) (qu : q ≤ x+7*H) :
    1 ≤ quotient n p - quotient n q := by
  obtain ⟨pr,_,lo,hp⟩ := gp
  obtain ⟨qr,_,lq,hq⟩ := gq
  have tp := strip bad pr lo hp
  have tq := strip bad qr lq hq
  have a := edge_error (T := 14*H) (n := n) (P := quotient n p) (Q := quotient n q)
    (p := p) (q := q) (by omega) (by omega) ⟨tp.1,by unfold quotient; omega⟩ ⟨tq.1,by unfold quotient; omega⟩
  have b := mul_le_mul_of_nonneg_right (show 14*(q:ℤ) ≤ 15*x by omega) (Int.natCast_nonneg H)
  have c := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ (q:ℤ)-p by omega) (Int.natCast_nonneg n)
  by_contra! h
  have v := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (p:ℤ)*q by positivity)
    (show quotient n p - quotient n q ≤ 0 by omega)
  linarith only [a.1,b,c,hi,v]

/-- For large n, five primes in two short windows suffice. -/
theorem high_hit {k n x H p q r s t : ℕ} (w : Windows k x H p q r s t)
    (hi : 15*(x:ℤ)*H < n) (hn : n < k^2) : Hit k n := by
  by_contra bad
  obtain ⟨half,hpos,sm,gp,gq,gr,gs,gt,p1,pq,q2,r1,rs,st,t2,tight⟩ := w
  have u := jump bad half sm hi gp gq pq (by omega)
  have v1 := jump bad half sm hi gr gs rs (by omega)
  have v2 := jump bad half sm hi gs gt st t2
  have v : 2 ≤ quotient n r - quotient n t := by omega
  have tp := strip bad gp.1 gp.2.2.1 gp.2.2.2
  have tq := strip bad gq.1 gq.2.2.1 gq.2.2.2
  have tr := strip bad gr.1 gr.2.2.1 gr.2.2.2
  have tt := strip bad gt.1 gt.2.2.1 gt.2.2.2
  have ea := edge_error (T := 2*H) (n := n) (P := quotient n p) (Q := quotient n q)
    (p := p) (q := q) (by omega) (by omega) ⟨tp.1,by unfold quotient; omega⟩ ⟨tq.1,by unfold quotient; omega⟩
  have eb := edge_error (T := 14*H) (n := n) (P := quotient n r) (Q := quotient n t)
    (p := r) (q := t) (by omega) (by omega) ⟨tr.1,by unfold quotient; omega⟩ ⟨tt.1,by unfold quotient; omega⟩
  have qa := mul_le_mul_of_nonneg_right (show 20*(q:ℤ) ≤ 21*x by omega) (Int.natCast_nonneg H)
  have tb := mul_le_mul_of_nonneg_right (show 14*(t:ℤ) ≤ 15*x by omega) (Int.natCast_nonneg H)
  have xh : 100*(H:ℤ) ≤ x := by omega
  have xp : 0 < (x:ℤ) := by omega
  have hp : 0 < (H:ℤ) := by omega
  have a1 : (x:ℤ)^2 ≤ (p:ℤ)*q := by rw [sq]; gcongr; omega
  have a2 : (p:ℤ)*q ≤ ((x:ℤ)+H)^2 := by rw [sq]; gcongr <;> omega
  have b1 : ((x:ℤ)+6*H)^2 ≤ (r:ℤ)*t := by rw [sq]; gcongr <;> omega
  have b2 : (r:ℤ)*t ≤ ((x:ℤ)+7*H)^2 := by rw [sq]; gcongr <;> omega
  have hbig := mul_le_mul_of_nonneg_right xh (Int.natCast_nonneg H)
  have lo := gr.2.2.1
  have h4 : (n:ℤ) < 4*((r:ℤ)*t) := by
    have kn : (n:ℤ) < (k:ℤ)^2 := by exact_mod_cast hn
    have h : (k:ℤ)^2 ≤ (2*(r:ℤ))*(2*(t:ℤ)) := by rw [sq]; gcongr <;> omega
    linarith only [kn,h]
  have v' : quotient n r - quotient n t ≤ 4*((t:ℤ)-r) := by
    by_contra! nh
    have h1 := mul_le_mul_of_nonneg_left
      (show 4*((t:ℤ)-r)+1 ≤ quotient n r - quotient n t by omega)
      (show 0 ≤ (r:ℤ)*t by positivity)
    have h2 := mul_lt_mul_of_pos_right h4 (show 0 < (t:ℤ)-r by omega)
    have h3 := mul_le_mul_of_nonneg_left xh xp.le
    linarith only [h1,h2,h3,eb.2,tb,b1,hbig,sq_nonneg (H:ℤ),mul_pos xp hp]
  exact two_edges (A := (p:ℤ)*q) (B := (r:ℤ)*t) (n := n) xp hp (by omega) (by omega)
    (show (2:ℤ) ∣ (q:ℤ)-p from by
      obtain ⟨i,h⟩ := gp.1.odd_of_ne_two (by have := gp.2.1; omega)
      obtain ⟨j,h'⟩ := gq.1.odd_of_ne_two (by have := gq.2.1; omega)
      omega)
    (show (2:ℤ) ∣ (t:ℤ)-r from by
      obtain ⟨i,h⟩ := gr.1.odd_of_ne_two (by have := gr.2.1; omega)
      obtain ⟨j,h'⟩ := gt.1.odd_of_ne_two (by have := gt.2.1; omega)
      omega)
    u v v' a1 (by linarith only [a2,b1,sq_nonneg (H:ℤ)])
    (by linarith only [b2,a1,hbig,sq_nonneg (H:ℤ)])
    (by constructor <;> linarith only [ea.1,ea.2,qa])
    (by constructor <;> linarith only [eb.1,eb.2,tb]) tight


/-- For small n only the first and last prime in the two windows are needed. -/
theorem low_hit {k n x H p q r s t : ℕ} (w : Windows k x H p q r s t)
    (hn : 2*k ≤ n) (low : 7*(n:ℤ)*H + 3*(x:ℤ)*H < (x:ℤ)^2) : Hit k n := by
  by_contra bad
  obtain ⟨half,hpos,sm,gp,_,_,_,gt,p1,pq,q2,r1,rs,st,t2,_⟩ := w
  have tp := strip bad gp.1 gp.2.2.1 gp.2.2.2
  have tt := strip bad gt.1 gt.2.2.1 gt.2.2.2
  change 0 < (p:ℤ)*quotient n p-n ∧ (p:ℤ)*quotient n p-n ≤ 2*p-k at tp
  change 0 < (t:ℤ)*quotient n t-n ∧ (t:ℤ)*quotient n t-n ≤ 2*t-k at tt
  have h3 : 3 ≤ n/t := (Nat.le_div_iff_mul_le gt.1.pos).mpr (by omega)
  have h4 : 4 ≤ quotient n t := by unfold quotient; omega
  have jump' : 1 ≤ quotient n p - quotient n t := by
    by_contra! h
    have a := mul_le_mul_of_nonneg_left (show quotient n p ≤ quotient n t by omega)
      (Int.natCast_nonneg p)
    have b := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (t:ℤ)-p by omega)
    have c : 2*(t:ℤ)-k < 4*((t:ℤ)-p) := by omega
    linarith only [a,b,c,tp.1,tt.2]
  have b1 := mul_le_mul_of_nonneg_left jump' (show 0 ≤ (p:ℤ)*t by positivity)
  have b2 := mul_le_mul_of_nonneg_left (show (t:ℤ)-p ≤ 7*H by omega) (Int.natCast_nonneg n)
  have b3 := mul_le_mul_of_nonneg_left (show (p:ℤ)*quotient n p-n ≤ 2*H by omega)
    (Int.natCast_nonneg t)
  have b4 := mul_le_mul_of_nonneg_right (show 2*(t:ℤ) ≤ 3*x by omega) (Int.natCast_nonneg H)
  have b5 := mul_pos (show 0 < (p:ℤ) by omega) tt.1
  have b6 : (x:ℤ)^2 ≤ (p:ℤ)*t := by rw [sq]; gcongr; omega
  linarith only [b1,b2,b3,b4,b5,b6,low]

#print axioms two_edges
#print axioms high_hit
#print axioms low_hit
end IIS
