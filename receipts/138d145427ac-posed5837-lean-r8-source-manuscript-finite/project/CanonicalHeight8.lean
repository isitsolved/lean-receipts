import RowFull8

/-! A computable necessary condition for the finite remainder. Use the
largest divisor of gcd(N,k) prime to p in place of the existential L. -/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication
variable {p N k m : ℕ} {s : ℤ}

theorem height_canonical (hr : (p,s,N,k) ∈ remaining) (hs : 2*k < N) :
    let D := ordCompl[p] (N.gcd k)
    1 < D ∧ p^(k/D) ≤ 2*N := by
  obtain ⟨L,H,hpl,hN,hk,hL,hh⟩ := height_power hr hs
  have hdiv := Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_gcd hN (show L ∣ k from ⟨H,hk⟩)) hpl
  have hpos := Nat.ordCompl_pos p (Nat.gcd_pos_of_pos_left k (by omega : 0<N)).ne'
  have hle := Nat.le_of_dvd hpos hdiv
  refine ⟨hL.trans_le hle, le_trans (Nat.pow_le_pow_right (show p.Prime from hr.1).pos ?_) hh⟩
  have hl : 0 < L := by omega
  calc
    _ ≤ k/L := Nat.div_le_div_left hle hl
    _ = H := by rw [hk,Nat.mul_div_cancel_left _ hl]

/-- Either failed test certifies irreducibility away from the four
explicit families. No numerical cutoff is required. -/
theorem irreducible_by_canonical_height (hp : p.Prime) (hs : s=1 ∨ s= -1)
    (hk : 0<k) (hn : 2*k < N) (hne : ¬exceptional p s N k)
    (ht : let D := ordCompl[p] (N.gcd k)
          D ≤ 1 ∨ 2*N < p^(k/D)) :
    Irreducible (X^(N+1)-X^N-C ((s:ℚ)*(p:ℚ)^k) : ℚ[X]) := by
  by_contra hred
  have hr : (p,s,N,k) ∈ remaining := ⟨hp,hs,by omega,hk,hne,hred⟩
  obtain ⟨hd,hb⟩ := height_canonical hr hn
  exact ht.elim hd.not_ge hb.not_gt

theorem height_canonical_doubled (hr : (p,m,k) ∈ counterexamples) (hs : 2*k < m) :
    let D := ordCompl[p] ((2*m).gcd (2*k))
    1 < D ∧ p^(2*k/D) ≤ 4*m := by
  have h := height_canonical ((mem_iff p m k).mp hr).2 (by omega)
  rwa [show 4*m = 2*(2*m) by omega]

theorem height_canonical_original (hr : (p,m,k) ∈ counterexamples) (hs : 2*k < m) :
    p^(k/(ordCompl[p] (m.gcd k))) ≤ 4*m := by
  have hp : p.Prime := hr.1
  have hp3 : 3 ≤ p := hr.2.1
  have h2 : ¬ p ∣ 2 := fun h => (show ¬p≤2 by omega) (Nat.le_of_dvd (by decide) h)
  have h := (height_canonical_doubled hr hs).2
  rwa [Nat.gcd_mul_left,Nat.ordCompl_mul,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd 2 hp).mpr (Or.inr h2),
    Nat.mul_div_mul_left _ _ (by decide : 0 < 2)] at h

theorem irreducible_original_by_canonical_height (hp : p.Prime) (hp3 : 3 ≤ p)
    (hk : 0<k) (hs : 2*k < m) (ht : 4*m < p^(k/(ordCompl[p] (m.gcd k)))) :
    Irreducible (X*(X^2+1)^m+C ((p:ℚ)^k) : ℚ[X]) := by
  by_contra hred
  exact ht.not_ge (height_canonical_original ⟨hp,hp3,by omega,hk,hred⟩ hs)

#print axioms height_canonical
#print axioms irreducible_by_canonical_height
#print axioms height_canonical_doubled
#print axioms height_canonical_original
#print axioms irreducible_original_by_canonical_height
end Trinomial.FiniteApplication
