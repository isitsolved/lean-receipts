import FinitenessTrinomials8

/-!
# Both choices of the adjacent coefficient

The sign ε denotes the coefficient of X^N, while the constant coefficient
is -s p^k. The substitution X ↦ -X turns the case ε = 1 into the case
ε = -1 after a change of the constant sign depending on the parity of N.
-/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication

/-- Exact polynomial identity before dropping the unit in front. -/
theorem adjacent_plus_comp_neg (p : ℕ) (s : ℤ) (N k : ℕ) :
    (X^(N+1)+X^N-C ((s:ℚ)*(p:ℚ)^k) : ℚ[X]).comp (-X) =
      (-1)^(N+1) * (X^(N+1)-X^N-C ((((-1:ℤ)^(N+1)*s:ℤ):ℚ)*(p:ℚ)^k)) := by
  rw [sub_comp,add_comp,pow_comp,pow_comp,X_comp,C_comp,neg_pow (X : ℚ[X]) (N+1),neg_pow (X : ℚ[X]) N,
    Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  simp only [map_mul,map_pow,map_neg,map_one]
  rw [pow_succ (-1 : ℚ[X])]
  rcases neg_one_pow_eq_or ℚ[X] N with h|h <;> rw [h] <;> ring

/-- The positive adjacent coefficient reduces exactly to the negative one.
The prime and sign conditions are unnecessary for the substitution. -/
theorem adjacent_plus_irreducible_iff (p : ℕ) (s : ℤ) (N k : ℕ) :
    Irreducible (X^(N+1)+X^N-C ((s:ℚ)*(p:ℚ)^k) : ℚ[X]) ↔
    Irreducible (X^(N+1)-X^N-C ((((-1:ℤ)^(N+1)*s:ℤ):ℚ)*(p:ℚ)^k) : ℚ[X]) := by
  have hcomp (f : ℚ[X]) : Irreducible (f.comp (-X)) ↔ Irreducible f := by
    exact MulEquiv.irreducible_iff (algEquivAevalNegX (R:=ℚ))
  rw [← hcomp, adjacent_plus_comp_neg, mul_comm ((-1:ℚ[X])^(N+1))]
  exact (associated_mul_unit_left _ _ (isUnit_neg_one.pow _)).irreducible_iff

lemma adjacent_constant_sign {ε s : ℤ} (hε : ε=1 ∨ ε= -1)
    (hs : s=1 ∨ s= -1) (N : ℕ) :
    (-ε)^(N+1)*s=1 ∨ (-ε)^(N+1)*s= -1 := by
  rcases hε with rfl|rfl
  · rcases neg_one_pow_eq_or ℤ (N+1) with h|h <;> rw [h] <;> omega
  · simpa using hs

lemma adjacent_sign_involution {ε : ℤ} (hε : ε=1 ∨ ε= -1) (s : ℤ) (N : ℕ) :
    (-ε)^(N+1)*((-ε)^(N+1)*s) = s := by
  rw [← mul_assoc,← pow_two,← pow_mul,Nat.mul_comm,pow_mul]
  rcases hε with rfl|rfl <;> simp

/-- Uniform substitution for either choice of the adjacent sign. -/
theorem adjacent_irreducible_iff (p : ℕ) {ε : ℤ} (hε : ε=1 ∨ ε= -1)
    (s : ℤ) (N k : ℕ) :
    Irreducible (X^(N+1)+C (ε:ℚ)*X^N-C ((s:ℚ)*(p:ℚ)^k) : ℚ[X]) ↔
      Irreducible (tri p ((-ε)^(N+1)*s) N k) := by
  rcases hε with rfl|rfl
  · rw [Int.cast_one,map_one,one_mul]
    exact adjacent_plus_irreducible_iff p s N k
  · simp [tri,sub_eq_add_neg]

/-- A single cutoff works simultaneously for both signs of both lower
coefficients and for every prime and prime-power exponent. -/
theorem eventually_classified_both_signs :
    ∃ n₀ : ℕ, ∀ (p : ℕ) (ε s : ℤ) (N k : ℕ), n₀ < N →
      p.Prime → (ε=1 ∨ ε= -1) → (s=1 ∨ s= -1) → 0 < k →
      (¬ Irreducible (X^(N+1)+C (ε:ℚ)*X^N-C ((s:ℚ)*(p:ℚ)^k) : ℚ[X]) ↔
        exceptional p ((-ε)^(N+1)*s) N k) := by
  obtain ⟨n₀,h⟩ := eventually_classified
  refine ⟨n₀,?_⟩
  intro p ε s N k hN hp hε hs hk
  rw [adjacent_irreducible_iff p hε]
  exact h p _ N k hN hp (adjacent_constant_sign hε hs N) hk

/-- The case of a positive second coefficient in the original notation. -/
theorem eventually_classified_plus :
    ∃ n₀ : ℕ, ∀ (p : ℕ) (s : ℤ) (N k : ℕ), n₀ < N →
      p.Prime → (s=1 ∨ s= -1) → 0 < k →
      (¬ Irreducible (X^(N+1)+X^N-C ((s:ℚ)*(p:ℚ)^k) : ℚ[X]) ↔
        exceptional p ((-1)^(N+1)*s) N k) := by
  obtain ⟨n₀,h⟩ := eventually_classified_both_signs
  refine ⟨n₀,?_⟩
  intro p s N k hN hp hs hk
  simpa only [Int.cast_one,map_one,one_mul] using h p 1 s N k hN hp (Or.inl rfl) hs hk

/-- The joint exceptional remainder, in coordinates (p, ε, s, N, k). -/
def adjacent_remaining : Set (ℕ × ℤ × ℤ × ℕ × ℕ) :=
  {x | let (p,ε,s,N,k) := x
    p.Prime ∧ (ε=1 ∨ ε= -1) ∧ (s=1 ∨ s= -1) ∧ 0<N ∧ 0<k ∧
    ¬ exceptional p ((-ε)^(N+1)*s) N k ∧
    ¬ Irreducible (X^(N+1)+C (ε:ℚ)*X^N-C ((s:ℚ)*(p:ℚ)^k) : ℚ[X])}

/-- Joint finiteness follows by taking two images of the original finite
remainder. This also controls the parameters at the bounded degrees. -/
theorem adjacent_remaining_finite : adjacent_remaining.Finite := by
  let S : Set ℤ := {1,-1}
  have hS : S.Finite := (Set.finite_singleton (-1:ℤ)).insert 1
  let restore : ℤ × (ℕ × ℤ × ℕ × ℕ) → ℕ × ℤ × ℤ × ℕ × ℕ :=
    fun ⟨ε,p,s,N,k⟩ => (p,ε,(-ε)^(N+1)*s,N,k)
  apply ((hS.prod remaining_finite).image restore).subset
  rintro ⟨p,ε,s,N,k⟩ ⟨hp,hε,hs,hN,hk,hne,hred⟩
  have hε' : ε ∈ S := by simpa [S] using hε
  have hm : (p,(-ε)^(N+1)*s,N,k) ∈ remaining := by
    exact ⟨hp,adjacent_constant_sign hε hs N,hN,hk,hne,
      mt (adjacent_irreducible_iff p hε s N k).mpr hred⟩
  exact ⟨(ε,p,(-ε)^(N+1)*s,N,k),⟨hε',hm⟩,by simp [restore,adjacent_sign_involution hε]⟩

#print axioms adjacent_plus_comp_neg
#print axioms adjacent_plus_irreducible_iff
#print axioms adjacent_irreducible_iff
#print axioms eventually_classified_both_signs
#print axioms eventually_classified_plus
#print axioms adjacent_remaining_finite
end Trinomial.FiniteApplication
