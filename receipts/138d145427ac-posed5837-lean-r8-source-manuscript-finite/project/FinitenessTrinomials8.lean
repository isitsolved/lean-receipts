import RowFiniteness8
import RowNoMiddle8
import PadicField8Seven

/-!
# Prime-power trinomials with adjacent exponents

The hypotheses of the argument are discharged on one and the same pair of
integer factors. The only cutoff in the final theorem is existential.
No statement that the finite remainder is empty is used or concluded.
-/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication

/-- Section 7 for an arbitrary actual pair. -/
theorem RowPair.seven {p N k L E H u b : ℕ} {s : ℤ} {A B : ℤ[X]}
    (hr : (p,s,N,k) ∈ remaining) (f : RowPair p s N k A B L E H u b)
    (hm : 100000000 ≤ Mlog N) (hl : ¬p ∣ L) : Seven p N H := by
  let _ : Fact p.Prime := ⟨hr.1⟩
  rcases f.seven_or_middle hr hm hl with h | ⟨A₁,B₁,g,hall⟩
  · exact h
  · exact (f.not_all_middle hr hm hl g hall).elim

theorem arithmetic_bound_proved : arithmetic_bound := by
  intro p s N k hr hs hm
  obtain ⟨A,B,L,E,H,u,b,hl,f⟩ := rows_exist hr hs.le
  exact ⟨A,B,L,E,H,u,b,hl,f,f.seven hr hm hl⟩

/-- Main theorem of the 18-page manuscript. The prime, sign and
both positive exponents vary simultaneously. -/
theorem remaining_finite : remaining.Finite :=
  finite_of_seven arithmetic_bound_proved

/-- Corollary for all odd primes. -/
theorem counterexamples_finite : counterexamples.Finite :=
  finite_counterexamples remaining_finite

/-- In particular, the subfamily of Bhattacharjee's Conjecture 9.1
has at most finitely many exceptional triples. -/
theorem posed5837_finite :
    {x : ℕ × ℕ × ℕ | let (p,m,k) := x
      Nat.Prime p ∧ p%4 = 3 ∧ 0 < m ∧ 0 < k ∧
      ¬ Irreducible (X * (X^2 + 1)^m + C ((p : ℚ)^k) : ℚ[X])}.Finite :=
  finite_posed5837 remaining_finite

/-- The four listed families describe reducibility for all sufficiently
large N, with one bound independent of p, the sign and k. -/
theorem eventually_classified :
    ∃ n₀ : ℕ, ∀ (p : ℕ) (s : ℤ) (N k : ℕ), n₀ < N →
      p.Prime → (s=1 ∨ s= -1) → 0 < k →
      (¬ Irreducible (X^(N+1)-X^N-C ((s:ℚ)*(p:ℚ)^k) : ℚ[X]) ↔ exceptional p s N k) := by
  obtain ⟨C,hC⟩ := exists_degreeBound remaining_finite
  refine ⟨C,?_⟩
  intro p s N k hn hp hs hk
  refine ⟨?_,exceptional_reducible (by omega)⟩
  intro hred
  by_contra he
  exact hn.not_ge (hC p s N k ⟨hp,hs,by omega,hk,he,hred⟩)

/-- One existential uniform bound also suffices for every odd prime
and every positive prime-power exponent in the original family. -/
theorem eventually_original :
    ∃ m₀ : ℕ, ∀ p m k : ℕ, m₀ < m → p.Prime → 3 ≤ p → 0 < k →
      Irreducible (X*(X^2+1)^m+C ((p:ℚ)^k) : ℚ[X]) := by
  obtain ⟨C,hC⟩ := exists_degreeBound remaining_finite
  refine ⟨C,?_⟩
  intro p m k hm hp hp3 hk
  by_contra hred
  have he : (p,m,k) ∈ counterexamples := ⟨hp,hp3,by omega,hk,hred⟩
  have := hC p 1 (2*m) (2*k) ((mem_iff _ _ _).mp he).2
  omega

#print axioms RowPair.seven
#print axioms arithmetic_bound_proved
#print axioms remaining_finite
#print axioms counterexamples_finite
#print axioms posed5837_finite
#print axioms eventually_classified
#print axioms eventually_original
end Trinomial.FiniteApplication
