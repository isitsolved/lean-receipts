import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- An explicit proof of the common prime factor transformation for the ray argument in Scale.lean.
   The last theorem takes an arbitrary four-square representation of the prime. -/

namespace FourSquareTransform

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Quad

def N (q : Quad) : ℤ := q.a^2 + q.b^2 + q.c^2 + q.d^2

def conj (q : Quad) : Quad := ⟨q.a, -q.b, -q.c, -q.d⟩

def mul (q r : Quad) : Quad :=
  ⟨q.a*r.a - q.b*r.b - q.c*r.c - q.d*r.d,
   q.a*r.b + q.b*r.a + q.c*r.d - q.d*r.c,
   q.a*r.c - q.b*r.d + q.c*r.a + q.d*r.b,
   q.a*r.d + q.b*r.c - q.c*r.b + q.d*r.a⟩

def scale (q : Quad) (s : ℤ) : Quad := ⟨s*q.a,s*q.b,s*q.c,s*q.d⟩

def clearAt (q : Quad) (p : ℤ) : Prop := ¬p ∣ q.a ∧ ¬p ∣ q.b ∧ ¬p ∣ q.c ∧ ¬p ∣ q.d

def full (q : Quad) : Prop := q.a ≠ 0 ∧ q.b ≠ 0 ∧ q.c ≠ 0 ∧ q.d ≠ 0

theorem N_mul (x y : Quad) : (x.mul y).N = x.N*y.N := by
  simp only [N,mul]
  ring

private theorem assoc (x y z : Quad) : (x.mul y).mul z = x.mul (y.mul z) := by
  simp only [mul]
  congr 1 <;> ring

private theorem conj_mul (x y : Quad) : (x.mul y).conj = y.conj.mul x.conj := by
  simp only [mul,conj]
  congr 1 <;> ring

private theorem middle (x r y : Quad) :
    (x.mul r).mul (r.conj.mul y) = (x.mul y).scale r.N := by
  rw [← assoc, assoc x]
  have hh : r.mul r.conj = ⟨r.N,0,0,0⟩ := by
    simp only [mul,conj,N]
    congr 1 <;> ring
  rw [hh]
  simp only [mul,scale]
  congr 1 <;> ring

private theorem cancel (p x y u v : ℤ) (hp : Prime p) (h2 : ¬ p ∣ 2)
    (hx : ¬ p ∣ x) (hv : ¬ p ∣ v) (h : p ∣ 2*(y*u-x*v)) : ¬ p ∣ u := by
  intro hu
  have hsub := (hp.dvd_or_dvd h).resolve_left h2
  have hd : p ∣ x*v := by
    have z := Int.dvd_sub (show p ∣ y*u from Int.dvd_mul_of_dvd_right hu) hsub
    simpa using z
  exact hv ((hp.dvd_or_dvd hd).resolve_left hx)

-- X = q*v*r and Y = q*r. Both X*conj(Y) and conj(Y)*X vanish modulo p.
private theorem proportional (p : ℤ) (hp : Prime p) (h2 : ¬p ∣ 2)
    (q r v : Quad) (hq : q.N = p) (hr : r.N = p)
    (hy : (q.mul r).clearAt p) (hx : ¬p ∣ ((q.mul v).mul r).a) :
    ((q.mul v).mul r).clearAt p := by
  let x := (q.mul v).mul r
  let y := q.mul r
  let u := (q.mul v).mul q.conj
  let w := (r.conj.mul v).mul r
  have e1 : x.mul y.conj = u.scale p := by
    unfold x y u
    rw [conj_mul, middle, hr]
  have e2 : y.conj.mul x = w.scale p := by
    have hc : q.conj.conj = q := by cases q; simp [conj]
    have hn : q.conj.N = q.N := by simp [conj,N]
    unfold x y w
    have fact := middle r.conj q.conj (v.mul r)
    rw [hc,hn,hq] at fact
    rw [conj_mul, assoc q v r, assoc r.conj v r]
    exact fact
  refine ⟨hx, ?_, ?_, ?_⟩
  · apply cancel p x.a y.a x.b y.b hp h2 hx hy.2.1
    refine ⟨u.b+w.b, ?_⟩
    calc
      _ = (x.mul y.conj).b + (y.conj.mul x).b := by simp only [mul,conj]; ring
      _ = _ := by rw [e1,e2]; simp only [scale]; ring
  · apply cancel p x.a y.a x.c y.c hp h2 hx hy.2.2.1
    refine ⟨u.c+w.c, ?_⟩
    calc
      _ = (x.mul y.conj).c + (y.conj.mul x).c := by simp only [mul,conj]; ring
      _ = _ := by rw [e1,e2]; simp only [scale]; ring
  · apply cancel p x.a y.a x.d y.d hp h2 hx hy.2.2.2
    refine ⟨u.d+w.d, ?_⟩
    calc
      _ = (x.mul y.conj).d + (y.conj.mul x).d := by simp only [mul,conj]; ring
      _ = _ := by rw [e1,e2]; simp only [scale]; ring

private def flip (v : Quad) : Quad := ⟨-v.a,v.b,v.c,v.d⟩

private theorem transform (p : ℤ) (hp : Prime p) (h2 : ¬p ∣ 2)
    (q r v : Quad) (hq : q.N = p) (hr : r.N = p)
    (hy : (q.mul r).clearAt p) (hv : ¬p ∣ v.a) :
    ∃ x : Quad, x.N = p^2 * v.N ∧ x.clearAt p := by
  by_cases hx : p ∣ ((q.mul v).mul r).a
  · have hx' : ¬p ∣ ((q.mul v.flip).mul r).a := by
      intro hh
      have hdiff := Int.dvd_sub hx hh
      rw [show ((q.mul v).mul r).a-((q.mul v.flip).mul r).a = 2*(v.a*(q.mul r).a)
          by simp only [mul,flip]; ring] at hdiff
      exact hy.1 ((hp.dvd_or_dvd ((hp.dvd_or_dvd hdiff).resolve_left h2)).resolve_left hv)
    have hf : v.flip.N = v.N := by simp [flip,N]
    refine ⟨_,?_,proportional p hp h2 q r v.flip hq hr hy hx'⟩
    rw [N_mul,N_mul,hq,hr,hf]
    ring
  · refine ⟨_,?_,proportional p hp h2 q r v hq hr hy hx⟩
    rw [N_mul,N_mul,hq,hr]
    ring

private theorem notMultiple (p a : ℤ) (hp : 0 < p) (ha : a ≠ 0) (h : a^2 < p^2) : ¬ p ∣ a := by
  intro hd
  have hle := Int.le_of_dvd (show 0 < (a.natAbs:ℤ) by omega) (Int.dvd_natAbs.mpr hd)
  have hsq : p^2 ≤ (a.natAbs:ℤ)^2 := by nlinarith
  rw [Int.natAbs_sq] at hsq
  omega

private theorem allClear (x : Quad) (p : ℤ) (hp : 0 < p) (hn : x.N = p^2)
    (hx : x.full) : x.clearAt p := by
  obtain ⟨a,b,c,d⟩ := hx
  have ha := sq_pos_of_ne_zero a
  have hb := sq_pos_of_ne_zero b
  have hc := sq_pos_of_ne_zero c
  have hd := sq_pos_of_ne_zero d
  unfold N at hn
  exact ⟨notMultiple p _ hp a (by omega), notMultiple p _ hp b (by omega),
    notMultiple p _ hp c (by omega), notMultiple p _ hp d (by omega)⟩

private def PairFor (p : ℤ) : Prop :=
  ∃ q r : Quad, q.N = p ∧ r.N = p ∧ (q.mul r).full

private theorem pairTwo (a b p : ℤ) (ha : 0 < a) (hb : 0 < b) (hn : a^2+b^2 = p) :
    PairFor p := by
  refine ⟨⟨a,b,0,0⟩, ⟨a,0,b,0⟩, by simpa [N] using hn, by simpa [N] using hn, ?_⟩
  have h1 := mul_ne_zero (ne_of_gt ha) (ne_of_gt ha)
  have h2 := mul_ne_zero (ne_of_gt ha) (ne_of_gt hb)
  have h3 := mul_ne_zero (ne_of_gt hb) (ne_of_gt ha)
  have h4 := mul_ne_zero (ne_of_gt hb) (ne_of_gt hb)
  simp [full,mul,h1,h2,h3,h4]

private theorem pairThree (a b c p : ℤ) (ha : b < a) (hb : 0 < b) (hc : 0 < c)
    (hn : a^2+b^2+c^2 = p) : PairFor p := by
  refine ⟨⟨a,b,c,0⟩, ⟨a,b,0,c⟩, by simpa [N] using hn, by simpa [N] using hn, ?_⟩
  have hab : 0 < a*b := mul_pos (by omega) hb
  have hac : 0 < c*(a-b) := mul_pos hc (by omega)
  have ha2 : 0 < (a+b)*(a-b) := mul_pos (by omega) (by omega)
  have hcc := Int.sq_nonneg c
  simp only [full,mul]
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

private theorem pairFour (a b c d p : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hn : a^2+b^2+c^2+d^2 = p) (ho : p%2 = 1) : PairFor p := by
  refine ⟨⟨a,b,c,d⟩, ⟨a,b,c,d⟩, hn, hn, ?_⟩
  have hab := mul_pos ha hb
  have hac := mul_pos ha hc
  have had := mul_pos ha hd
  have he : 2*a^2 ≠ p := by omega
  simp only [full,mul]
  exact ⟨by intro h; apply he; nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

-- Four-input sorting network for selecting one of the three formulas above.
private theorem comparePair (a b : ℕ) :
    (max a b)^2+(min a b)^2 = a^2+b^2 := by
  by_cases h : b ≤ a
  · rw [max_eq_left h,min_eq_right h]
  · rw [max_eq_right (by omega),min_eq_left (by omega),Nat.add_comm]

private theorem arrange (p : ℕ) (rep : ∃ a b c d : ℕ, a^2+b^2+c^2+d^2 = p) :
    ∃ a b c d : ℕ, d ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a^2+b^2+c^2+d^2 = p := by
  obtain ⟨x,y,z,w,he⟩ := rep
  let i := max x y
  let j := min x y
  let k := max z w
  let l := min z w
  let u := min i k
  let v := max j l
  have e1 := comparePair x y
  have e2 := comparePair z w
  have e3 := comparePair i k
  have e4 := comparePair j l
  have e5 := comparePair u v
  change i^2+j^2=x^2+y^2 at e1
  change k^2+l^2=z^2+w^2 at e2
  change (max i k)^2+u^2=i^2+k^2 at e3
  change v^2+(min j l)^2=j^2+l^2 at e4
  exact ⟨max i k,max u v,min u v,min j l,by omega,by omega,by omega,by omega⟩

private theorem chooseFactors (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (rep : ∃ a b c d : ℕ, a^2+b^2+c^2+d^2 = p) : PairFor p := by
  obtain ⟨a,b,c,d,hdc,hcb,hba,he⟩ := arrange p rep
  have hb : 0 < b := by
    apply Classical.byContradiction
    intro h
    have hb0 : b = 0 := by omega
    have hc0 : c = 0 := by omega
    have hd0 : d = 0 := by omega
    have hs : a*a = p := by simpa [hb0,hc0,hd0,pow_two] using he
    have hn : a ≠ 1 := by intro h1; rw [h1] at hs; omega
    exact Nat.not_prime_mul hn hn (hs.symm ▸ hp)
  have hcast : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2 = p := by
    rw [← he]
    simp only [Int.natCast_add,Int.natCast_pow]
  by_cases hd : 0 < d
  · obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    exact pairFour a b c d p (by omega) (by omega) (by omega) (by omega) hcast (by omega)
  have hd0 : d = 0 := by omega
  have h3 : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2 = p := by simpa [hd0] using hcast
  by_cases hc : 0 < c
  · by_cases hab : b < a
    · exact pairThree a b c p (by omega) (by omega) (by omega) h3
    have hac : c < a := by
      apply Classical.byContradiction
      intro hh
      have h1 : a = b := by omega
      have h2 : b = c := by omega
      have hdiv : 3 ∣ p := by
        refine ⟨c^2, ?_⟩
        rw [← he,h1,h2,hd0]
        ring
      have hx := hp.eq_one_or_self_of_dvd 3 hdiv
      omega
    exact pairThree a c b p (by omega) (by omega) (by omega) (by omega)
  have hc0 : c = 0 := by omega
  exact pairTwo a b p (by omega) (by omega) (by simpa [hc0] using h3)

-- Permute the four coordinates before applying this result so that p does not
-- divide the first. Multiplying its witness by p^(j-1) gives the general lift.
theorem removeCommonPrime (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (rep : ∃ a b c d : ℕ, a^2+b^2+c^2+d^2 = p) (v : Quad) (hv : ¬(p:ℤ) ∣ v.a) :
    ∃ x : Quad, x.N = (p:ℤ)^2 * v.N ∧ x.clearAt p := by
  obtain ⟨q,r,hq,hr,hfull⟩ := chooseFactors p hp h5 rep
  have hnorm : (q.mul r).N = (p:ℤ)^2 := by rw [N_mul,hq,hr,pow_two]
  have h2 : ¬ (p:ℤ) ∣ 2 := by
    intro hd
    have hle := Int.le_of_dvd (by decide : (0:ℤ) < 2) hd
    omega
  exact transform p (Nat.prime_iff_prime_int.mp hp) h2 q r v hq hr
    (allClear _ _ (by omega) hnorm hfull) hv

private theorem scaledNotEqual (p t h x : ℤ) (ht : t ≠ 0) (hd : t*p ∣ h)
    (hx : ¬ p ∣ x) : (t*x).natAbs ≠ h.natAbs := by
  obtain ⟨k,rfl⟩ := hd
  intro he
  apply hx
  rcases Int.natAbs_eq_natAbs_iff.mp he with e|e
  · exact ⟨k,mul_left_cancel₀ ht (by rw [e,mul_assoc])⟩
  · exact ⟨-k,mul_left_cancel₀ ht (by rw [e]; ring)⟩

-- If the original representation is (t*p)*v and t*p divides the forbidden h,
-- transform it, preserving its norm and avoiding both signs of h.
theorem avoidScaled (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (rep : ∃ a b c d : ℕ, a^2+b^2+c^2+d^2 = p)
    (v : Quad) (hv : ¬(p:ℤ) ∣ v.a) (t h : ℤ) (ht : t ≠ 0) (hd : t*(p:ℤ) ∣ h) :
    ∃ x : Quad, x.N = (t*(p:ℤ))^2*v.N ∧ x.a.natAbs ≠ h.natAbs ∧
      x.b.natAbs ≠ h.natAbs ∧ x.c.natAbs ≠ h.natAbs ∧ x.d.natAbs ≠ h.natAbs := by
  obtain ⟨x,hn,ha,hb,hc,hd'⟩ := removeCommonPrime p hp h5 rep v hv
  refine ⟨x.scale t, ?_, scaledNotEqual _ _ _ _ ht hd ha,
    scaledNotEqual _ _ _ _ ht hd hb, scaledNotEqual _ _ _ _ ht hd hc,
    scaledNotEqual _ _ _ _ ht hd hd'⟩
  have e : (x.scale t).N = t^2*x.N := by simp only [scale,N]; ring
  rw [e,hn]
  ring

#print axioms removeCommonPrime
#print axioms avoidScaled
end Quad
end FourSquareTransform
