import Thresholds
import Mathlib.Algebra.BigOperators.Associated

namespace FactorialSwitches
open Finset

def marked (H : Finset ℕ) (u : ℕ → ℕ) : Finset ℕ := H.image (fun p => p * u p)

/-- The large marker is uniquely recoverable from a marked factor. -/
theorem marked_inj (H : Finset ℕ) (B : ℕ) (u : ℕ → ℕ)
    (pr : ∀ p ∈ H, p.Prime) (large : ∀ p ∈ H, B < p)
    (size : ∀ p ∈ H, 0 < u p ∧ u p ≤ B) :
    Set.InjOn (fun p => p * u p) (↑H : Set ℕ) := by
  intro p hp l hl eq
  change p * u p = l * u l at eq
  have dv : p ∣ l*u l := by rw [← eq]; exact Nat.dvd_mul_right p (u p)
  rcases (pr p hp).dvd_mul.mp dv with h|h
  · exact ((Nat.dvd_prime (pr l hl)).mp h).resolve_left (pr p hp).ne_one
  · have := Nat.le_of_dvd (size l hl).1 h
    have := (size l hl).2
    have := large p hp
    omega

theorem marked_prod (H : Finset ℕ) (B : ℕ) (u : ℕ → ℕ)
    (pr : ∀ p ∈ H, p.Prime) (large : ∀ p ∈ H, B < p)
    (size : ∀ p ∈ H, 0 < u p ∧ u p ≤ B) :
    (∏ x ∈ marked H u, x) = (∏ p ∈ H, p) * ∏ p ∈ H, u p := by
  unfold marked
  rw [prod_image (marked_inj H B u pr large size),prod_mul_distrib]

theorem marked_disjoint (H K : Finset ℕ) (u : ℕ → ℕ)
    (free : ∀ a ∈ K, ∀ p ∈ H, ¬p ∣ a) : Disjoint K (marked H u) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx mark
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp mark
  exact free _ hx p hp (Nat.dvd_mul_right _ _)

/-- A reassignment preserving the product of the cofactors retains the
entire omitted product, even with an arbitrary untouched background. -/
theorem switch_product (H K : Finset ℕ) (B : ℕ) (u v : ℕ → ℕ)
    (pr : ∀ p ∈ H, p.Prime) (large : ∀ p ∈ H, B < p)
    (old : ∀ p ∈ H, 0 < u p ∧ u p ≤ B) (new : ∀ p ∈ H, 0 < v p ∧ v p ≤ B)
    (free : ∀ a ∈ K, ∀ p ∈ H, ¬p ∣ a)
    (cofactors : ∏ p ∈ H, u p = ∏ p ∈ H, v p) :
    (∏ x ∈ K ∪ marked H u, x) = ∏ x ∈ K ∪ marked H v, x := by
  rw [prod_union (marked_disjoint H K u free),prod_union (marked_disjoint H K v free),
    marked_prod H B u pr large old,marked_prod H B v pr large new,cofactors]

/-- The selected factors after switching give the same target in the same interval. -/
theorem switch_selected (A H K : Finset ℕ) (B target : ℕ) (u v : ℕ → ℕ)
    (pr : ∀ p ∈ H, p.Prime) (large : ∀ p ∈ H, B < p)
    (old : ∀ p ∈ H, 0 < u p ∧ u p ≤ B) (new : ∀ p ∈ H, 0 < v p ∧ v p ≤ B)
    (free : ∀ a ∈ K, ∀ p ∈ H, ¬p ∣ a)
    (cofactors : ∏ p ∈ H, u p = ∏ p ∈ H, v p)
    (within : K ∪ marked H v ⊆ A) (pos : ∀ a ∈ A, 0 < a)
    (target_eq : target * (∏ x ∈ K ∪ marked H u, x) = ∏ x ∈ A, x) :
    ∏ x ∈ A \ (K ∪ marked H v), x = target := by
  have same := switch_product H K B u v pr large old new free cofactors
  rw [same] at target_eq
  have mul := (Finset.prod_sdiff (f := id) within).trans target_eq.symm
  exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos (fun i hi => pos i (within hi))) mul

/-- The reassigned labels themselves can be recovered uniquely from the new omitted set. -/
theorem recover_label (H K : Finset ℕ) (B : ℕ) (u v : ℕ → ℕ)
    (pr : ∀ p ∈ H, p.Prime) (large : ∀ p ∈ H, B < p)
    (new : ∀ p ∈ H, 0 < v p ∧ v p ≤ B) (free : ∀ a ∈ K, ∀ p ∈ H, ¬p ∣ a)
    (sets : K ∪ marked H u = K ∪ marked H v) (p : ℕ) (hp : p ∈ H) : u p = v p := by
  have mem : p*u p ∈ K ∪ marked H u := Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hp))
  rw [sets] at mem
  rcases Finset.mem_union.mp mem with h|h
  · exact False.elim (free _ h p hp (Nat.dvd_mul_right _ _))
  obtain ⟨l,hl,e⟩ := Finset.mem_image.mp h
  have dv : p ∣ l*v l := by rw [e]; exact Nat.dvd_mul_right _ _
  rcases (pr p hp).dvd_mul.mp dv with h|h
  · have eq := ((Nat.dvd_prime (pr l hl)).mp h).resolve_left (pr p hp).ne_one
    subst l
    exact Nat.eq_of_mul_eq_mul_left (pr p hp).pos e.symm
  · have := Nat.le_of_dvd (new l hl).1 h
    have := (new l hl).2
    have := large p hp
    omega

#print axioms switch_selected
#print axioms recover_label
#print axioms marked_inj
#print axioms switch_product
end FactorialSwitches
