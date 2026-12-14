import FinitenessTrinomials8
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! §1. The four exceptional families in the notation of the manuscript.
The conversion of the last two families holds for every integer s:
equality to a root of unity already forces s = 1 or s = -1. -/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication

lemma primitive_sign_iff {z : ℂ} {d a : ℕ} (hz : IsPrimitiveRoot z d)
    (ha : a < d) (hneg : z^a = -1) (n : ℕ) (s : ℤ) :
    z^n = (s:ℂ) ↔ (s = 1 ∧ n%d = 0) ∨ (s = -1 ∧ n%d = a) := by
  have hd : 0 < d := Nat.zero_le a |>.trans_lt ha
  have hmod : z^(n%d) = z^n := by rw [hz.eq_orderOf,pow_mod_orderOf]
  have hpow (j : ℕ) (hj : j < d) : z^n = z^j ↔ n%d = j := by
    rw [← hmod]
    exact ⟨hz.pow_inj (Nat.mod_lt n hd) hj,fun h => by rw [h]⟩
  have h1 : z^n = 1 ↔ n%d = 0 := by simpa only [pow_zero] using hpow 0 hd
  have h2 : z^n = -1 ↔ n%d = a := by rw [← hneg]; exact hpow a ha
  constructor
  · intro he
    have hn := congrArg norm he
    rw [norm_pow,hz.norm'_eq_one hd.ne',one_pow,Complex.norm_intCast] at hn
    have hs : (1:ℤ) = |s| := by exact_mod_cast hn
    rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp hs.symm with rfl | rfl
    · exact Or.inl ⟨rfl,h1.mp (by simpa using he)⟩
    · exact Or.inr ⟨rfl,h2.mp (by simpa using he)⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · simpa using h1.mpr h
    · simpa using h2.mpr h

theorem fourth_exception_iff (k : ℕ) (s : ℤ) :
    Complex.I^(k+1) = (s:ℂ) ↔
      (s = 1 ∧ (k+1)%4 = 0) ∨ (s = -1 ∧ (k+1)%4 = 2) :=
  primitive_sign_iff Complex.isPrimitiveRoot_I (by decide) Complex.I_sq _ _

theorem sixth_exception_iff (k : ℕ) (s : ℤ) :
    Complex.exp (Complex.I * Real.pi * ((k:ℂ)+1) / 3) = (s:ℂ) ↔
      (s = 1 ∧ (k+1)%6 = 0) ∨ (s = -1 ∧ (k+1)%6 = 3) := by
  let z := Complex.exp (Complex.I * Real.pi / 3)
  have hz : IsPrimitiveRoot z 6 := by
    have he : Complex.I * Real.pi / 3 = 2 * Real.pi * Complex.I / (↑(6:ℕ):ℂ) := by
      push_cast
      ring
    unfold z
    rw [he]
    exact Complex.isPrimitiveRoot_exp 6 (by decide)
  have ha : z^3 = -1 := by
    unfold z
    rw [← Complex.exp_nat_mul,← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  have he : Complex.exp (Complex.I * Real.pi * ((k:ℂ)+1) / 3) = z^(k+1) := by
    unfold z
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he]
  exact primitive_sign_iff hz (by decide) ha _ _

def exceptionalRoots (p : ℕ) (s : ℤ) (N k : ℕ) : Prop :=
  (p = 2 ∧ k = 1 ∧ s = (-1)^(N+1)) ∨
  (p = 2 ∧ k = N ∧ s = 1) ∨
  (p = 2 ∧ N = 2*k ∧ Complex.I^(k+1) = (s:ℂ)) ∨
  (p = 3 ∧ N = 2*k ∧ Complex.exp (Complex.I * Real.pi * ((k:ℂ)+1) / 3) = (s:ℂ))

theorem exceptional_iff_roots (p : ℕ) (s : ℤ) (N k : ℕ) :
    exceptional p s N k ↔ exceptionalRoots p s N k := by
  rw [exceptional,exceptionalRoots,fourth_exception_iff,sixth_exception_iff]

/-- §1, with its original complex equalities and unrestricted prime,
sign and two positive exponents. -/
theorem manuscript_finite :
    {x : ℕ × ℤ × ℕ × ℕ | let (p,s,N,k) := x
      Nat.Prime p ∧ (s = 1 ∨ s = -1) ∧ 0 < N ∧ 0 < k ∧
      ¬ ((p = 2 ∧ k = 1 ∧ s = (-1)^(N+1)) ∨
        (p = 2 ∧ k = N ∧ s = 1) ∨
        (p = 2 ∧ N = 2*k ∧ Complex.I^(k+1) = (s:ℂ)) ∨
        (p = 3 ∧ N = 2*k ∧ Complex.exp (Complex.I * Real.pi * ((k:ℂ)+1) / 3) = (s:ℂ))) ∧
      ¬ Irreducible (X^(N+1)-X^N-C ((s:ℚ)*(p:ℚ)^k) : ℚ[X])}.Finite := by
  simpa only [remaining,exceptional_iff_roots,exceptionalRoots] using remaining_finite

theorem eventually_classified_roots :
    ∃ n₀ : ℕ, ∀ (p : ℕ) (s : ℤ) (N k : ℕ), n₀ < N →
      p.Prime → (s=1 ∨ s= -1) → 0 < k →
      (¬ Irreducible (X^(N+1)-X^N-C ((s:ℚ)*(p:ℚ)^k) : ℚ[X]) ↔ exceptionalRoots p s N k) := by
  simpa only [exceptional_iff_roots] using eventually_classified

#print axioms fourth_exception_iff
#print axioms sixth_exception_iff
#print axioms exceptional_iff_roots
#print axioms manuscript_finite
#print axioms eventually_classified_roots
end Trinomial.FiniteApplication
