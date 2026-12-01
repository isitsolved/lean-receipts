import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Counting outputs of one ordinary-coordinate extension in the primitive-pair construction.
Only the list of positions on each side survives in an output. A compatible bijection can send
each index to at most b possible partners. -/
namespace Erdos824Pairing
open Finset
open scoped BigOperators

theorem compatible_count {α : Type*} [DecidableEq α] {k : ℕ} (a b : Fin k → α) (r : ℕ)
    (hc : ∀ x, (univ.filter fun i => b i = x).card ≤ r) :
    (univ.filter fun π : Equiv.Perm (Fin k) => ∀ i, a i = b (π i)).card ≤ r^k := by
  classical
  let choices (i : Fin k) := univ.filter fun j => b j = a i
  calc
    _ ≤ (Fintype.piFinset choices).card := by
      apply Finset.card_le_card_of_injOn (fun (π : Equiv.Perm (Fin k)) => (fun i => π i))
      · intro π hπ
        have h := (mem_filter.mp hπ).2
        exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _,(h i).symm⟩
      · intro π _ τ _ h
        exact Equiv.ext (fun i => congrFun h i)
    _ = ∏ i, (choices i).card := Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin k, r := Finset.prod_le_prod fun i _ => hc (a i)
    _ = r^k := by simp

/-- If every permutation has at least z realizations and each label occurs on at most
r right positions, at least factorial(k) * z / r^k distinct outputs are required. -/
theorem multiplicity_bound {α : Type*} [DecidableEq α] {k : ℕ}
    (O : Finset ((Fin k → α) × (Fin k → α))) (r z : ℕ)
    (hc : ∀ o∈O, ∀ x, (univ.filter fun i => o.2 i = x).card ≤ r)
    (hm : ∀ π : Equiv.Perm (Fin k), z ≤ (O.filter fun o => ∀ i, o.1 i = o.2 (π i)).card) :
    k.factorial * z ≤ O.card * r^k := by
  classical
  calc
    _ = ∑ _π : Equiv.Perm (Fin k), z := by simp [Fintype.card_perm]
    _ ≤ ∑ π : Equiv.Perm (Fin k), (O.filter fun o => ∀ i, o.1 i = o.2 (π i)).card :=
      Finset.sum_le_sum fun π _ => hm π
    _ = ∑ o ∈ O, (univ.filter fun π : Equiv.Perm (Fin k) => ∀ i, o.1 i = o.2 (π i)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _o ∈ O, r^k := Finset.sum_le_sum fun o ho => compatible_count o.1 o.2 r (hc o ho)
    _ = _ := by simp

#print axioms multiplicity_bound
end Erdos824Pairing
