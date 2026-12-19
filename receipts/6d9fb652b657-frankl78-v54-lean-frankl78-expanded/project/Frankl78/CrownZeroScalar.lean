import Frankl78.CrownMatch

/-! V22: arithmetic exclusion of the full zero-joint domain, conditional
on the physical matching-crown reduction. V48 bounds the two weighted
sums directly. Splitting on j and n then leaves linear arithmetic
in each of eight cases. -/
namespace Frankl78

structure ZeroRankCapsV22 (W M a b p q SP SQ : ℕ) : Prop where
  ppos : 1≤p
  qpos : 1≤q
  pmax : p+2≤W
  qmax : q+2≤W
  cross : p+q≤W+2
  left : SP≤p*a
  right : SQ≤q*b
  plusTwo : p+q=W+2 → 1≤M ∧ SP+a≤p*a+M ∧ SQ+b≤q*b+M
  plusOne : p+q=W+1 → SP+a≤p*a+q+(W-q)*min M (q/2) ∧
    SQ+b≤q*b+p+(W-p)*min M (p/2)

set_option maxHeartbeats 2000000
/-- Put as much weight as possible on the larger star. -/
private theorem c22_mix {p q a b t u : ℕ} (hs : p+q≤t+u) (hp : p≤u) (hq : q≤u) :
    p*a+q*b≤t*(min a b)+u*(max a b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h]
    nlinarith [Nat.mul_le_mul_right a hs]
  · rw [min_eq_right h,max_eq_left h]
    nlinarith [Nat.mul_le_mul_right b hs]

/-- The four alternatives are p+q at most n-2, p+q equal to n,
and p+q equal to n-1 split according to whether one rank is three. -/
private theorem c22_caps {n M a b p q SP SQ : ℕ} (hn : 13≤n)
    (H : ZeroRankCapsV22 (n-2) M a b p q SP SQ) :
    let x := min a b
    let y := max a b
    SP+SQ ≤ 2*x+(n-4)*y ∨
    SP+SQ+a+b ≤ 4*x+(n-4)*y+2*M ∨
    (SP+SQ ≤ 3*x+(n-4)*y ∧
     SP+SQ+a+b ≤ 3*x+(n-4)*y+(n-1)+(2*M+(n-5))) ∨
    (SP+SQ ≤ 4*x+(n-5)*y ∧
     SP+SQ+a+b ≤ 4*x+(n-5)*y+(n-1)+(n-3)*M) := by
  rcases H with ⟨hp,hq,hpmax,hqmax,hcross,hSP,hSQ,h2,h1⟩
  dsimp only
  by_cases h : p+q≤n-2
  · left
    exact (Nat.add_le_add hSP hSQ).trans (c22_mix (by omega) (by omega) (by omega))
  by_cases h' : p+q=n
  · right; left
    obtain ⟨_,hp',hq'⟩ := h2 (by omega)
    have hc := c22_mix (a:=a) (b:=b) (p:=p) (q:=q) (t:=4) (u:=n-4) (by omega) (by omega) (by omega)
    omega
  obtain ⟨hp',hq'⟩ := h1 (by omega)
  right; right
  by_cases hm : p=3 ∨ q=3
  · left
    have hc := c22_mix (a:=a) (b:=b) (p:=p) (q:=q) (t:=3) (u:=n-4) (by omega) (by omega) (by omega)
    refine ⟨by omega,?_⟩
    rcases hm with hm|hm
    · have hL := Nat.mul_le_mul (show n-2-q≤2 by omega) (show min M (q/2)≤M by omega)
      have hR := Nat.mul_le_mul (show n-2-p≤n-5 by omega) (show min M (p/2)≤1 by omega)
      omega
    · have hL := Nat.mul_le_mul (show n-2-p≤2 by omega) (show min M (p/2)≤M by omega)
      have hR := Nat.mul_le_mul (show n-2-q≤n-5 by omega) (show min M (q/2)≤1 by omega)
      omega
  · right
    have hc := c22_mix (a:=a) (b:=b) (p:=p) (q:=q) (t:=4) (u:=n-5) (by omega) (by omega) (by omega)
    have hL := Nat.mul_le_mul_left (n-2-q) (show min M (q/2)≤M by omega)
    have hR := Nat.mul_le_mul_left (n-2-p) (show min M (p/2)≤M by omega)
    have he : (n-2-q)*M+(n-2-p)*M=(n-3)*M := by
      rw [←Nat.add_mul, show n-2-q+(n-2-p)=n-3 by omega]
    exact ⟨by omega,by omega⟩

/-- The affine tail floor 21B ≤ 36E+142 suffices for every zero-joint
state of §9.1, even with the two matching-edge caps relaxed independently. -/

theorem crown_zero_scalar_v22 {k j n h g w a b B L p q SP SQ E I : ℕ}
    (H : CrownScalar k j n 0 h g w a b B)
    (hL : 2*L≤n) (hL0 : j=0 → 2*L+1≤n)
    (hLj : j≤L) (hsmall : j=0 → k<h+5 → L=0)
    (hrank : ZeroRankCapsV22 (n-2) (L-j) a b p q SP SQ)
    (htail : 21*B≤36*E+142)
    (hinc : I+4*L+(if j=0 then (k-h)+(k-w)
      else (k-5-h)+(k-h-g)+(k-w))≤n*(k-n))
    (hscore : (n-1)*(a+b)+3*(B-1)+E≤I+SP+SQ) : False := by
  rcases H with ⟨hk,hj,hn,hh,hw,hkw,hr,hg,ha,hb,hB⟩
  have hc := c22_caps hn hrank
  have hn16 : n≤16 := by
    by_cases hz : j=0
    · omega
    · have he : j=1 := by omega
      simp [he] at hg
      omega
  clear hrank
  by_cases hz : j=0
  · subst j
    simp only [if_pos rfl,Nat.sub_zero] at hg hinc hc
    interval_cases n <;> norm_num at hinc hscore hc <;> omega
  · have he : j=1 := by omega
    subst j
    simp only [Nat.one_ne_zero,if_false] at hg hinc
    interval_cases n <;> norm_num at hinc hscore hc <;> omega

end Frankl78

namespace Frankl78
variable {α : Type*} [DecidableEq α]

/-- Mathematical interface to the physical stars: the scalar exclusion is
fed by the rank sums of actual families, and the actual tail, not by a
Boolean claim that a search completed. The crown and matching reductions
remain to be connected to this interface. -/
theorem crown_zero_from_geometry_v22 {X : Finset α} {P Q T J : Family α}
    {k j n h g w a b B L I : ℕ}
    (H : CrownScalar k j n 0 h g w a b B)
    (hX : X.card=n-2) (hPcard : P.card=a) (hQcard : Q.card=b) (hTcard : T.card=B)
    (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hsubP : ∀ A∈P,A⊆X) (hsubQ : ∀ A∈Q,A⊆X)
    (hrP : ∀ A∈P,1≤A.card ∧ A.card+2≤X.card)
    (hrQ : ∀ A∈Q,1≤A.card ∧ A.card+2≤X.card)
    (hJ : CrownPairsV22 X J) (hJcard : J.card≤L-j) (hcross : CrownCrossV22 P Q J)
    (hTU : UC T) (hT0 : (∅ : Finset α)∈T)
    (hrT : ∀ A∈T,A≠∅→3≤A.card)
    (hL : 2*L≤n) (hL0 : j=0 → 2*L+1≤n)
    (hLj : j≤L) (hsmall : j=0 → k<h+5 → L=0)
    (hinc : I+4*L+(if j=0 then (k-h)+(k-w) else
      (k-5-h)+(k-h-g)+(k-w))≤n*(k-n))
    (hscore : (n-1)*(a+b)+crownRankSum T≤I+crownRankSum P+crownRankSum Q) : False := by
  obtain ⟨E,hE,hlinear⟩ := crown_tail_linear_v22 hTU hT0 hrT
  obtain ⟨p,q,hp,hq,hpmax,hqmax,hcross',hcapP,hcapQ,h2,h1⟩ :=
    crown_star_capacities_v22 hP hQ hsubP hsubQ hrP hrQ hJ hJcard hcross
  simp only [hX,hPcard,hQcard] at hpmax hqmax hcross' hcapP hcapQ h2 h1
  rw [hTcard] at hE hlinear
  apply crown_zero_scalar_v22 H hL hL0 hLj hsmall
    (⟨hp,hq,hpmax,hqmax,hcross',hcapP,hcapQ,h2,h1⟩ :
      ZeroRankCapsV22 (n-2) (L-j) a b p q (crownRankSum P) (crownRankSum Q)) hlinear hinc
  rw [hE] at hscore
  simpa only [Nat.add_assoc] using hscore

#print axioms crown_zero_scalar_v22
#print axioms crown_zero_from_geometry_v22
end Frankl78
