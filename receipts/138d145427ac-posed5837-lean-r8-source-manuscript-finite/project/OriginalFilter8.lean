import HeightBoth8
import LocalBlock8Odd
import RowQuadratic8
import EffectiveDegree

/-!
Effective restrictions on the *whole* original family. No slope or
asymptotic cutoff is assumed. This argument is independent of the
Fourier inversion, the final compactness argument and finiteness.
-/
noncomputable section
open Polynomial Trinomial.LocalBlock8
namespace Trinomial.FiniteApplication
variable {p N k m : ℕ} {s : ℤ}

theorem odd_rows (hr : (p,s,N,k) ∈ remaining) (hp3 : 3 ≤ p)
    (hs : 3*k ≤ 2*N) : HasRows p s N k := by
  obtain ⟨A,B,u,v,f⟩ := initial_pair hr
  have hn : 0 < N := hr.2.2.1
  have hd := Nat.gcd_pos_of_pos_left k hn
  have he : 3*(k/N.gcd k) ≤ 2*(N/N.gcd k) := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [mul_left_comm,← f.splitk,mul_left_comm (N.gcd k),← f.splitN]
    exact hs
  obtain ⟨P,L,a,b,hP,hL,hu,hv,hl,ra,rb⟩ := full_divisibility_odd hr.1 hp3 hr.2.1 he
    f.positive f.reduced f.count f.first f.second f.left.monic f.right.monic
    f.degA f.degB f.constA f.constB f.eqn
  exact ⟨A,B,L,_,_,a,b,hl,f.lift hP hL hu hv ra rb⟩

theorem original_filter (hr : (p,m,k) ∈ counterexamples) :
    let D := ordCompl[p] (m.gcd k)
    1 < D ∧ p^(k/D) ≤ 2*m := by
  have hp : p.Prime := hr.1
  have hp3 : 3 ≤ p := hr.2.1
  have hm : 0 < m := hr.2.2.1
  obtain ⟨hs,hnd⟩ := original_slope hr
  have ht := ((mem_iff _ _ _).mp hr).2
  obtain ⟨A,B,L,E,H,u,b,hpl,f⟩ := odd_rows ht hp3 (by omega)
  have hL : 2 < L := by
    have := f.count
    have := f.first
    have := f.second
    have := f.not_two_all ht
    omega
  have hdv := Nat.dvd_ordCompl_of_dvd_not_dvd
    (Nat.dvd_gcd (show L ∣ 2*m from ⟨E,f.splitN⟩) (show L ∣ 2*k from ⟨H,f.splitk⟩)) hpl
  have h2 : ¬ p ∣ 2 := fun h => (show ¬p≤2 by omega) (Nat.le_of_dvd (by decide) h)
  rw [Nat.gcd_mul_left,Nat.ordCompl_mul,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd 2 hp).mpr (Or.inr h2)] at hdv
  have hpos := Nat.ordCompl_pos p (Nat.gcd_pos_of_pos_left k hm).ne'
  have hle := Nat.le_of_dvd (Nat.mul_pos (by decide) hpos) hdv
  refine ⟨by omega,le_trans (Nat.pow_le_pow_right hp.pos ?_) (f.sharp_height ht hnd)⟩
  have hl : 0 < L := by omega
  calc
    _ = (2*k)/(2 * ordCompl[p] (m.gcd k)) := (Nat.mul_div_mul_left _ _ (by decide : 0 < 2)).symm
    _ ≤ (2*k)/L := Nat.div_le_div_left hle hl
    _ = H := by rw [f.splitk,Nat.mul_div_cancel_left _ hl]

theorem irreducible_by_filter (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 0 < m) (hk : 0 < k)
    (hf : let D := ordCompl[p] (m.gcd k)
          D ≤ 1 ∨ 2*m < p^(k/D)) :
    Irreducible (X*(X^2+1)^m+C ((p:ℚ)^k) : ℚ[X]) := by
  by_contra hred
  obtain ⟨hD,hQ⟩ := original_filter (p:=p) (m:=m) (k:=k) ⟨hp,hp3,hm,hk,hred⟩
  exact hf.elim hD.not_ge hQ.not_gt

/-- Includes the coprime case a = 0, and imposes no upper bound on a. -/
theorem irreducible_gcd_prime_power (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 0 < m)
    (hk : 0 < k) {a : ℕ} (hg : m.gcd k = p^a) :
    Irreducible (X*(X^2+1)^m+C ((p:ℚ)^k) : ℚ[X]) :=
  irreducible_by_filter hp hp3 hm hk (Or.inl (by rw [hg,Nat.ordCompl_self_pow hp]))

/-- In particular, a counterexample has p ≤ 2m. -/
theorem prime_linear_bound (hr : (p,m,k) ∈ counterexamples) : p ≤ 2*m := by
  obtain ⟨hD,hQ⟩ := original_filter hr
  have hk : 0 < k := hr.2.2.2.1
  have hdk := dvd_trans (Nat.ordCompl_dvd (m.gcd k) p) (Nat.gcd_dvd_right m k)
  have hpos := Nat.div_pos (Nat.le_of_dvd hk hdk) (show 0 < ordCompl[p] (m.gcd k) by omega)
  exact (Nat.le_self_pow hpos.ne' p).trans hQ

#print axioms odd_rows
#print axioms original_filter
#print axioms irreducible_by_filter
#print axioms irreducible_gcd_prime_power
#print axioms prime_linear_bound
end Trinomial.FiniteApplication
