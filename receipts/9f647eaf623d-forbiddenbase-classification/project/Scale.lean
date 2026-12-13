import Mathlib.NumberTheory.SumFourSquares
import CommonPrime
import Candidates

/- A counterexample after stripping powers of four cannot lie on a ray
   with any of the listed primitive norms, provided some entry is prime to 3. -/
namespace ForbiddenBase
open FourSquareTransform

/-- A counterexample to completeness of the obstruction table. -/
structure Bad (h n : ℤ) : Prop where
  pos : 0 < h
  mod4 : n % 4 ≠ 0
  unlisted : ¬ Base h.natAbs n.natAbs
  forbidden : ¬ Avoids h.natAbs n.natAbs

def Free (h x : ℤ) := x ≠ h ∧ x ≠ -h
def Trapped (h x y z : ℤ) := Bad h (h^2+x^2+y^2+z^2)
def Jam (h x y : ℤ) :=
  x+y = 2*h ∨ x+y = -h ∨ 2*y-x = h ∨ 2*y-x = -5*h ∨
    2*x-y = h ∨ 2*x-y = -5*h

theorem Bad.contradiction {h n : ℤ} (B : Bad h n) (a b c d : ℤ)
    (ha : a.natAbs ≠ h.natAbs) (hb : b.natAbs ≠ h.natAbs)
    (hc : c.natAbs ≠ h.natAbs) (hd : d.natAbs ≠ h.natAbs)
    (he : a^2+b^2+c^2+d^2=n) : False := by
  have hn : 0 ≤ n := by
    have := sq_nonneg a
    have := sq_nonneg b
    have := sq_nonneg c
    have := sq_nonneg d
    omega
  apply B.forbidden
  refine ⟨a.natAbs,b.natAbs,c.natAbs,d.natAbs,ha,hb,hc,hd,?_⟩
  apply Int.natCast_inj.mp
  simp only [Int.natCast_add, Int.natCast_pow, Int.natAbs_sq, Int.natAbs_of_nonneg hn]
  exact he

theorem Bad.block {h n : ℤ} (B : Bad h n) (a b c d : ℤ)
    (ha : Free h a) (hb : Free h b) (hc : Free h c) (hd : Free h d)
    (he : a^2+b^2+c^2+d^2=n) : False := by
  unfold Free at *
  exact B.contradiction a b c d (by omega) (by omega) (by omega) (by omega) he

theorem Bad.lift {h n : ℤ} (B : Bad h n)
    (a t m : ℤ) (hp : 0 < t) (ha : 0 < a) (hh : h=a*t) (hn : n=m*t^2)
    (hm : 0 ≤ m) : ¬ Avoids a.natAbs m.natAbs := by
  rintro ⟨r,s,u,v,hr,hs,hu,hv,he⟩
  have scale : ∀ x : ℕ, x ≠ a.natAbs → Free h (x*t) := by
    intro x hx
    constructor
    · intro eq
      have q : (x:ℤ)=a := mul_right_cancel₀ (ne_of_gt hp) (eq.trans hh)
      omega
    · intro eq
      have q : (x:ℤ) = -a := mul_right_cancel₀ (ne_of_gt hp)
        (by rw [eq,hh,neg_mul])
      omega
  apply B.block (r*t) (s*t) (u*t) (v*t) (scale r hr) (scale s hs) (scale u hu) (scale v hv)
  have e : (r:ℤ)^2+(s:ℤ)^2+(u:ℤ)^2+(v:ℤ)^2 = m := by
    have f := congrArg (fun z : ℕ => (z:ℤ)) he
    simpa only [Int.natCast_add, Int.natCast_pow, Int.natAbs_of_nonneg hm] using f
  rw [hn, ← e]
  ring

theorem Bad.liftPrime {h n : ℤ} (B : Bad h n) (t : ℤ) (v : Quad)
    (p : ℕ) (hp : p.Prime) (p5 : 5 ≤ p) (hd : (p:ℤ) ∣ t)
    (ht : 0 < t) (dh : t ∣ h) (hv : 0 < v.a ∧ v.a < (p:ℤ))
    (hn : n=v.N*t^2) : False := by
  obtain ⟨u,hu⟩ := hd
  have hu' : t = u*(p:ℤ) := hu.trans (mul_comm _ _)
  have nu : u ≠ 0 := by intro e; rw [e,mul_zero] at hu; omega
  have hv' : ¬(p:ℤ) ∣ v.a := fun e => (not_le_of_gt hv.2) (Int.le_of_dvd hv.1 e)
  obtain ⟨x,hx,xa,xb,xc,xd⟩ := Quad.avoidScaled p hp p5 (Nat.sum_four_squares p)
    v hv' u h nu (by rw [← hu']; exact dh)
  apply B.contradiction x.a x.b x.c x.d xa xb xc xd
  change x.N = n
  rw [hx,hn,← hu',mul_comm]

theorem Bad.ray {h n : ℤ} (B : Bad h n) (a b c d t : ℤ)
    (ha : 0 < a) (hh : h=a*t) (hn : n=(a^2+b^2+c^2+d^2)*t^2)
    (h3 : t%3 ≠ 0)
    (hc : (a^2+b^2+c^2+d^2)%4 = 0 ∨
      (a^2+b^2+c^2+d^2).natAbs ∈ candidate a.natAbs) : False := by
  let m := a^2+b^2+c^2+d^2
  change n=m*t^2 at hn
  have hm : 0 ≤ m := by
    unfold m
    have := sq_nonneg a
    have := sq_nonneg b
    have := sq_nonneg c
    have := sq_nonneg d
    omega
  have ht : 0 < t := by
    have := B.pos
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos ha.le h
    omega
  have h4 : m%4 ≠ 0 := by
    intro e
    apply B.mod4
    rw [hn,Int.mul_emod,e]
    simp
  have hs := (allCandidates a.natAbs m.natAbs (hc.resolve_left h4)).mp
    (B.lift a t m ht ha hh hn hm)
  by_cases e : t = 1
  · rw [e,mul_one] at hh
    rw [e,one_pow,mul_one] at hn
    rw [← hh,← hn] at hs
    exact B.unlisted hs
  have h2 : t%2 ≠ 0 := by
    intro h
    have eq : t^2=4*(t/2)^2 := by
      have hh : t = 2*(t/2) := by omega
      calc t^2 = (2*(t/2))^2 := congrArg (fun x : ℤ => x^2) hh
           _ = _ := by ring
    apply B.mod4
    rw [hn,eq,← mul_assoc,mul_comm m 4,mul_assoc]
    omega
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show t.natAbs ≠ 1 by omega)
  have hd : (p:ℤ) ∣ t := Int.ofNat_dvd_left.mpr dp
  have p5 : 5 ≤ p := by
    have h := hp.two_le
    have h4 : p ≠ 4 := by intro e; rw [e] at hp; exact (by decide : ¬ Nat.Prime 4) hp
    by_cases p2 : p = 2
    · rw [p2] at hd; omega
    by_cases p3 : p = 3
    · rw [p3] at hd; omega
    omega
  have dh : t ∣ h := ⟨a,hh.trans (mul_comm _ _)⟩
  have sm : a < 5 ∨ m = 79 := by
    rcases hs with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨_,e⟩
    · omega
    · omega
    · omega
    · simp [blocked5] at e; omega
  rcases sm with sm|sm
  · exact B.liftPrime t ⟨a,b,c,d⟩ p hp p5 hd ht dh (by simp only; omega) hn
  · rw [sm] at hn
    exact B.liftPrime t ⟨1,2,5,7⟩ p hp p5 hd ht dh (by simp only; omega) hn

/-- Test a fixed small integer shape by linear arithmetic and a closed calculation. -/
theorem Trapped.shape {h x y z : ℤ} (B : Trapped h x y z)
    (unit : h%3 ≠ 0 ∨ x%3 ≠ 0)
    (a b c d : ℤ)
    (e : h=a*(h/a) ∧ x=b*(h/a) ∧ y=c*(h/a) ∧ z=d*(h/a))
    (ok : 0 < a ∧ ((a^2+b^2+c^2+d^2)%4 = 0 ∨
      (a^2+b^2+c^2+d^2).natAbs ∈ candidate a.natAbs)) : False := by
  let t := h/a
  change h=a*t ∧ x=b*t ∧ y=c*t ∧ z=d*t at e
  obtain ⟨eh,ex,ey,ez⟩ := e
  have h3 : t%3 ≠ 0 := by
    intro e
    have hh : h%3 = 0 := by rw [eh,Int.mul_emod,e]; simp
    have xx : x%3 = 0 := by rw [ex,Int.mul_emod,e]; simp
    omega
  refine Bad.ray B a b c d t ok.1 eh ?_ h3 ok.2
  calc
    _ = (a*t)^2+(b*t)^2+(c*t)^2+(d*t)^2 := by
      exact congrArg (fun q : ℤ => q^2+x^2+y^2+z^2) eh |>.trans (by rw [ex,ey,ez])
    _ = _ := by ring

end ForbiddenBase
