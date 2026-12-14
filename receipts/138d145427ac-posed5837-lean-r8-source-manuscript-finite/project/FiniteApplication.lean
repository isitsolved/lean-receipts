import AllThree
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat

/-!
The implication in Section 1 of Finiteness-Trinomials.
Finiteness of the nonexceptional trinomial tuples is an explicit hypothesis.
A separate reduction gives a finite search from a bound on N alone.
-/

open Polynomial
noncomputable section
namespace Trinomial.FiniteApplication

/-- The four exceptions, with the two root-of-unity conditions in residue form.
The sign convention is X^(N+1) - X^N - s p^k. -/
def exceptional (p : ℕ) (s : ℤ) (N k : ℕ) : Prop :=
  (p = 2 ∧ k = 1 ∧ s = (-1)^(N+1)) ∨
  (p = 2 ∧ k = N ∧ s = 1) ∨
  (p = 2 ∧ N = 2*k ∧ ((s = 1 ∧ (k+1)%4 = 0) ∨ (s = -1 ∧ (k+1)%4 = 2))) ∨
  (p = 3 ∧ N = 2*k ∧ ((s = 1 ∧ (k+1)%6 = 0) ∨ (s = -1 ∧ (k+1)%6 = 3)))

def remaining : Set (ℕ × ℤ × ℕ × ℕ) :=
  {x | let (p,s,N,k) := x
       Nat.Prime p ∧ (s = 1 ∨ s = -1) ∧ 0 < N ∧ 0 < k ∧ ¬ exceptional p s N k ∧
       ¬ Irreducible (X^(N+1) - X^N - C ((s : ℚ)*(p : ℚ)^k) : ℚ[X])}

def counterexamples : Set (ℕ × ℕ × ℕ) :=
  {x | let (p,m,k) := x
       Nat.Prime p ∧ 3 ≤ p ∧ 0 < m ∧ 0 < k ∧
       ¬ Irreducible (X * (X^2 + 1)^m + C ((p : ℚ)^k) : ℚ[X])}

lemma no_exception {p : ℕ} (hp : 3 ≤ p) (m k : ℕ) : ¬ exceptional p 1 (2*m) (2*k) := by
  unfold exceptional
  omega

lemma even_reduction (p d m k : ℕ) (hp : 0 < p) (hd : 0 < d) :
    Irreducible (X*(X^(2*d)+1)^m + C ((p:ℚ)^k) : ℚ[X]) ↔
    Irreducible (X^(2*(d*m)+1) - X^(2*(d*m)) - C ((p:ℚ)^(2*(d*k))) : ℚ[X]) := by
  have e : (-(p:ℚ)^k)^(2*d) = (p:ℚ)^(2*(d*k)) := by
    rw [(even_two_mul d).neg_pow,← pow_mul,mul_comm k (2*d),mul_assoc]
  simpa only [e,mul_assoc,map_neg,sub_neg_eq_add] using
    (reduction (2*d) (by omega) m (-(p:ℚ)^k) (neg_ne_zero.mpr
      (pow_ne_zero _ (by exact_mod_cast hp.ne'))))

lemma mem_iff (p m k : ℕ) :
    (p,m,k) ∈ counterexamples ↔ 3 ≤ p ∧ (p,1,2*m,2*k) ∈ remaining := by
  simp only [counterexamples,remaining,Set.mem_ofPred_eq,Int.cast_one,one_mul]
  constructor
  · rintro ⟨hp,hp3,hm,hk,hr⟩
    refine ⟨hp3,hp,Or.inl trivial,by omega,by omega,no_exception hp3 m k,?_⟩
    have e := even_reduction p 1 m k hp.pos (by decide)
    simp only [one_mul,mul_one] at e
    exact mt e.mpr hr
  · rintro ⟨hp3,hp,_,hm,hk,_,hr⟩
    refine ⟨hp,hp3,by omega,by omega,?_⟩
    have e := even_reduction p 1 m k hp.pos (by decide)
    simp only [one_mul,mul_one] at e
    exact mt e.mp hr

/-- Section 1 corollary, conditional only on the stated trinomial finiteness theorem. -/
theorem finite_counterexamples (hmain : remaining.Finite) : counterexamples.Finite := by
  apply (hmain.image (fun x => (x.1,x.2.2.1/2,x.2.2.2/2))).subset
  rintro ⟨p,m,k⟩ h
  refine ⟨(p,1,2*m,2*k),((mem_iff p m k).mp h).2,?_⟩
  simp

/-- The subfamily in Conjecture 9.1. -/
theorem finite_posed5837 (hmain : remaining.Finite) :
    {x : ℕ × ℕ × ℕ | let (p,m,k) := x
      Nat.Prime p ∧ p%4 = 3 ∧ 0 < m ∧ 0 < k ∧
      ¬ Irreducible (X * (X^2 + 1)^m + C ((p : ℚ)^k) : ℚ[X])}.Finite := by
  apply (finite_counterexamples hmain).subset
  rintro ⟨p,m,k⟩ ⟨hp,hmod,hm,hk,hr⟩
  exact ⟨hp,by omega,hm,hk,hr⟩

/-- An upper bound on the single coordinate N of the remaining cases. -/
def degreeBound (B : ℕ) : Prop :=
  ∀ p s N k, (p,s,N,k) ∈ remaining → N ≤ B

theorem exists_degreeBound (hmain : remaining.Finite) : ∃ B, degreeBound B := by
  obtain ⟨B,hB⟩ := (hmain.image (fun x => x.2.2.1)).bddAbove
  exact ⟨B,fun p s N k h => hB ⟨(p,s,N,k),h,rfl⟩⟩

/-- Explicit necessary conditions. The inequalities k < m and p^k ≤ 2^m
do not use the finiteness theorem. -/
lemma small_constants {p m k : ℕ} (h : (p,m,k) ∈ counterexamples) :
    k < m ∧ p^k ≤ 2^m ∧ 4 ≤ m / m.gcd k := by
  obtain ⟨hp,hp3,hm,hk,hr⟩ := h
  have hpk := le_of_not_gt (mt (irreducible_of_two_pow_lt p m k hp hk) hr)
  have hkm : k < m := by
    by_contra! he
    exact (Nat.pow_lt_pow_left (show 2 < p by omega) hk.ne').not_ge
      (hpk.trans (Nat.pow_le_pow_right (by decide) he))
  have hn : ¬ m / m.gcd k ≤ 3 :=
    mt (irreducible_reduced_le_three p m k hp hp3 hm hk) hr
  exact ⟨hkm,hpk,by omega⟩

theorem search_box {B p m k : ℕ} (hb : degreeBound B) (h : (p,m,k) ∈ counterexamples) :
    m ≤ B/2 ∧ k < m ∧ p ≤ 2^(B/2) ∧ p^k ≤ 2^m ∧ 4 ≤ m / m.gcd k := by
  have hdm := hb _ _ _ _ ((mem_iff p m k).mp h).2
  have hm : m ≤ B/2 := by omega
  obtain ⟨hkm,hpk,he⟩ := small_constants h
  have hk : 0 < k := h.2.2.2.1
  exact ⟨hm,hkm,(Nat.le_self_pow hk.ne' p).trans
    (hpk.trans (Nat.pow_le_pow_right (by decide) hm)),hpk,he⟩

/-- With any explicit upper bound on N, the finite verification below would
suffice. Neither the numerical bound nor the verification is assumed globally. -/
theorem of_search_box {B : ℕ} (hb : degreeBound B)
    (check : ∀ p m k : ℕ, Nat.Prime p → p % 4 = 3 → 0 < m → 0 < k →
      m ≤ B/2 → k < m → p ≤ 2^(B/2) → p^k ≤ 2^m → 4 ≤ m / m.gcd k →
      Irreducible (X*(X^2+1)^m + C ((p:ℚ)^k) : ℚ[X])) :
    ∀ p m k : ℕ, Nat.Prime p → p % 4 = 3 → 0 < m → 0 < k →
      Irreducible (X*(X^2+1)^m + C ((p:ℚ)^k) : ℚ[X]) := by
  intro p m k hp hmod hm hk
  by_contra h
  have hc : (p,m,k) ∈ counterexamples := ⟨hp,by omega,hm,hk,h⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := search_box hb hc
  exact h (check p m k hp hmod hm hk h1 h2 h3 h4 h5)

/-- The same substitution handles all even inner exponents simultaneously. -/
theorem scale_even (p d m k : ℕ) (hp : 0 < p) (hd : 0 < d) :
    Irreducible (X*(X^(2*d)+1)^m + C ((p:ℚ)^k) : ℚ[X]) ↔
      Irreducible (X*(X^2+1)^(d*m) + C ((p:ℚ)^(d*k)) : ℚ[X]) := by
  have h1 := even_reduction p 1 (d*m) (d*k) hp (by decide)
  simp only [one_mul,mul_one] at h1
  exact (even_reduction p d m k hp hd).trans h1.symm

def evenCounterexamples : Set (ℕ × ℕ × ℕ × ℕ) :=
  {x | let (p,d,m,k) := x
       Nat.Prime p ∧ 3 ≤ p ∧ 0 < d ∧ 0 < m ∧ 0 < k ∧
       ¬ Irreducible (X*(X^(2*d)+1)^m + C ((p:ℚ)^k) : ℚ[X])}

lemma scaled_bad {p d m k : ℕ} (h : (p,d,m,k) ∈ evenCounterexamples) :
    (p,d*m,d*k) ∈ counterexamples := by
  obtain ⟨hp,hp3,hd,hm,hk,hr⟩ := h
  exact ⟨hp,hp3,Nat.mul_pos hd hm,Nat.mul_pos hd hk,mt (scale_even p d m k hp.pos hd).mpr hr⟩

/-- Unconditional restrictions for every even inner exponent. -/
theorem even_restrictions {p d m k : ℕ} (h : (p,d,m,k) ∈ evenCounterexamples) :
    k < m ∧ p^k ≤ 2^m ∧ 4 ≤ m / m.gcd k := by
  obtain ⟨hkm,hpk,he⟩ := small_constants (scaled_bad h)
  obtain ⟨_,_,hd,_,_,_⟩ := h
  rw [Nat.gcd_mul_left,Nat.mul_div_mul_left _ _ hd] at he
  refine ⟨?_,?_,he⟩
  · by_contra! hle
    exact hkm.not_ge (Nat.mul_le_mul_left d hle)
  · by_contra! hlt
    rw [mul_comm d k,mul_comm d m,pow_mul,pow_mul] at hpk
    exact (Nat.pow_lt_pow_left hlt hd.ne').not_ge hpk

theorem irreducible_even_small {p d m k : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hd : 0 < d) (hm : 0 < m) (hk : 0 < k) (he : m / m.gcd k ≤ 3 ∨ 2^m < p^k) :
    Irreducible (X*(X^(2*d)+1)^m + C ((p:ℚ)^k) : ℚ[X]) := by
  by_contra hr
  have hc : (p,d,m,k) ∈ evenCounterexamples := ⟨hp,hp3,hd,hm,hk,hr⟩
  obtain ⟨_,hpk,hred⟩ := even_restrictions hc
  omega

/-- Even when the half-exponent d varies, the same N cutoff controls
all four coordinates. -/
theorem finite_all_even_of_bound {B : ℕ} (hb : degreeBound B) :
    evenCounterexamples.Finite := by
  have h := Set.finite_Iic (B / 2)
  apply ((Set.finite_Iic (2^(B/2) : ℕ)).prod (h.prod (h.prod h))).subset
  rintro ⟨p,d,m,k⟩ ⟨hp,hp3,hd,hm,hk,hr⟩
  have hc := scaled_bad (p:=p) (d:=d) (m:=m) (k:=k) ⟨hp,hp3,hd,hm,hk,hr⟩
  obtain ⟨hdm,hdk,hp',_,_⟩ := search_box hb hc
  exact ⟨hp',(Nat.le_mul_of_pos_right d hm).trans hdm,(Nat.le_mul_of_pos_left m hd).trans hdm,
    (Nat.le_mul_of_pos_left k hd).trans (hdk.le.trans hdm)⟩

theorem finite_all_even (hmain : remaining.Finite) : evenCounterexamples.Finite := by
  obtain ⟨B,hB⟩ := exists_degreeBound hmain
  exact finite_all_even_of_bound hB

#print axioms scale_even
#print axioms even_restrictions
#print axioms irreducible_even_small
#print axioms finite_all_even
#print axioms finite_counterexamples
#print axioms finite_posed5837
#print axioms exists_degreeBound
#print axioms small_constants
#print axioms search_box
#print axioms of_search_box
end Trinomial.FiniteApplication
