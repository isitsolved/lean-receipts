import Thresholds
import Mathlib.Algebra.BigOperators.Associated
namespace FactorialThresholds
open Finset

def Representable (A : Finset ℕ) (t : ℕ) : Prop := ∃ S ⊆ A, ∏ a ∈ S, a = t

/-- A certificate pivot need only test subsets of the eligible factors divisible by p.
The remaining target is coprime to p and is itself representable if the original target is. -/
theorem prime_pivot {A : Finset ℕ} {t p : ℕ} (hp : p.Prime) (repr : Representable A t) :
    ∃ C ⊆ A.filter (fun a => p ∣ a ∧ a ∣ t), ∃ r, (∏ a ∈ C, a)*r=t ∧ ¬ p ∣ r ∧ Representable A r := by
  obtain ⟨S,sub,prod⟩ := repr
  let C := S.filter fun a => p ∣ a
  let R := S.filter fun a => ¬ p ∣ a
  refine ⟨C,?_,∏ a ∈ R, a,?_,?_,R,?_,rfl⟩
  · intro a ha
    obtain ⟨hs,dvd⟩ := mem_filter.mp ha
    have dt : a ∣ t := prod ▸ Finset.dvd_prod_of_mem id hs
    exact mem_filter.mpr ⟨sub hs,dvd,dt⟩
  · exact (prod_filter_mul_prod_filter_not S (fun a => p ∣ a) id).trans prod
  · intro dvd
    obtain ⟨a,ha,pa⟩ := ((Nat.prime_iff.mp hp).dvd_finset_prod_iff id).mp dvd
    exact (mem_filter.mp ha).2 pa
  · exact (filter_subset _ _).trans sub

/-- Sound rule for verifying a stored negative node in a prime-pivot certificate. -/
theorem pivot_excludes {A : Finset ℕ} {t p : ℕ} (hp : p.Prime)
    (test : ∀ C ⊆ A.filter (fun a => p ∣ a ∧ a ∣ t), ∀ r,
      (∏ a ∈ C, a)*r=t → ¬ p ∣ r → ¬ Representable A r) :
    ¬ Representable A t := by
  intro yes
  obtain ⟨C,hC,r,eq,free,child⟩ := prime_pivot hp yes
  exact test C hC r eq free child

#print axioms prime_pivot
#print axioms pivot_excludes
end FactorialThresholds
