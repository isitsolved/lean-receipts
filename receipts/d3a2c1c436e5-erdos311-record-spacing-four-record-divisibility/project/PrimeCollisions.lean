import Mathlib.Tactic
import Mathlib.Data.Int.ModEq

namespace ReciprocalRecords

def edges (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij => ij.1 < ij.2

def equalEdges {n k : ℕ} (a : Fin n → Fin k) : ℕ :=
  ((edges n).filter fun ij => a ij.1 = a ij.2).card

def taggedEdges {n : ℕ} (p : ℕ) (z : Fin n → ℤ) :=
  (edges n).filter fun ij => z ij.1 ≡ z ij.2 [ZMOD (p : ℤ)]

def detProduct {n : ℕ} (z : Fin n → ℤ) :=
  ∏ ij ∈ edges n, (z ij.2 - z ij.1)

/-- A local label identifies an integer's residue; different labels may represent equal residues. -/
theorem labelled_collisions {n k : ℕ} (p : ℕ) (z : Fin n → ℤ) (a : Fin n → Fin k)
    (h : ∀ i j, a i = a j → z i ≡ z j [ZMOD (p : ℤ)]) :
    equalEdges a ≤ (taggedEdges p z).card := by
  apply Finset.card_le_card
  intro ij hij
  simp only [Finset.mem_filter, taggedEdges] at *
  exact ⟨hij.1, h _ _ hij.2⟩

theorem divisor_from_edges {I : Type*} [DecidableEq I] (p : ℤ) (v : I → ℤ)
    (s : Finset I) : p ^ (s.filter fun i => p ∣ v i).card ∣ ∏ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    by_cases h : p ∣ v a
    · simp [Finset.filter_insert, h, ha, pow_succ, mul_comm] at ⊢
      exact mul_dvd_mul h ih
    · simp only [Finset.filter_insert, h, if_false]
      exact dvd_mul_of_dvd_right ih _

theorem collision_divisor {n : ℕ} (p : ℕ) (z : Fin n → ℤ) :
    (p : ℤ) ^ (taggedEdges p z).card ∣ detProduct z := by
  simpa only [taggedEdges, detProduct, Int.modEq_iff_dvd] using
    divisor_from_edges (p : ℤ) (fun ij : Fin n × Fin n => z ij.2 - z ij.1) (edges n)

/-- Distinct prime powers counted locally can all be multiplied. -/
theorem combined_divisor {n : ℕ} (z : Fin n → ℤ) (primes : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ primes, Nat.Prime p)
    (he : ∀ p ∈ primes, e p ≤ (taggedEdges p z).card) :
    (∏ p ∈ primes, p ^ e p) ∣ (detProduct z).natAbs := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro p h₁ q h₂ hn
    exact Nat.coprime_iff_isRelPrime.mp (((Nat.coprime_primes (hp _ h₁) (hp _ h₂)).mpr hn).pow _ _)
  · intro p h
    have hh := (pow_dvd_pow (p : ℤ) (he p h)).trans (collision_divisor p z)
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hh

theorem three_binary : ∀ a : Fin 3 → Fin 2, 1 ≤ equalEdges a := by decide +kernel
theorem five_binary : ∀ a : Fin 5 → Fin 2, 4 ≤ equalEdges a := by decide +kernel
theorem five_four : ∀ a : Fin 5 → Fin 4, 1 ≤ equalEdges a := by decide +kernel

/-- Four older entries have an identical value when their denominators are all below p. -/
theorem four_old_equal : ∀ a : Fin 5 → Fin 2,
    (∀ i : Fin 4, a i.castSucc = 0) → 6 ≤ equalEdges a := by decide +kernel

/-- With two labels on the older four entries at least two pairs agree. -/
theorem four_old_binary : ∀ a : Fin 5 → Fin 4,
    (∀ i : Fin 4, (a i.castSucc).val < 2) → 2 ≤ equalEdges a := by decide +kernel

end ReciprocalRecords
