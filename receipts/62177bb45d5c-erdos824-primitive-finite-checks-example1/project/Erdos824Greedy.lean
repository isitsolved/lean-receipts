import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! Counting assignments subject to a per-label capacity. -/
namespace Erdos824Greedy
open Finset
open scoped BigOperators

private theorem sum_counts_le {α : Type*} [DecidableEq α] (S : Finset α) (xs : List α) :
    ∑ x ∈ S, xs.count x ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib]
    by_cases ha : a ∈ S <;> simp [beq_iff_eq, ha] at * <;> omega

/-- At least r choices remain whenever the alphabet has at least r+n/b
members and n positions have been assigned. -/
theorem room {α : Type*} [DecidableEq α] (S : Finset α) (xs : List α)
    (b r : ℕ) (hb : 0 < b) (hS : r + xs.length / b ≤ S.card) :
    r ≤ (S.filter fun x => xs.count x < b).card := by
  let full := S.filter fun x => b ≤ xs.count x
  have hh : full.card * b ≤ xs.length := calc
    _ = ∑ _x ∈ full, b := by simp
    _ ≤ ∑ x ∈ full, xs.count x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
    _ ≤ xs.length := sum_counts_le full xs
  have hfull : full.card ≤ xs.length / b := (Nat.le_div_iff_mul_le hb).mpr hh
  have heq : (S.filter fun x => xs.count x < b).card + full.card = S.card := by
    simpa [full, not_lt] using S.card_filter_add_card_filter_not (fun x => xs.count x < b)
  omega

/-- The assignments in reverse order, with coordinate i drawn from S i. -/
def assignments {α : Type*} [DecidableEq α] (S : ℕ → Finset α) (b : ℕ) : ℕ → Finset (List α)
  | 0 => {[]}
  | i+1 => (assignments S b i).biUnion fun xs =>
      ((S i).filter fun x => xs.count x < b).image (fun x => x::xs)

theorem assignment_length {α : Type*} [DecidableEq α] {S : ℕ → Finset α} {b n : ℕ}
    {xs} (h : xs ∈ assignments S b n) : xs.length = n := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := by simpa [assignments] using h
    simp [this]
  | succ n ih =>
    obtain ⟨ys,hy,hx⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    simp [ih hy]

theorem assignment_counts {α : Type*} [DecidableEq α] {S : ℕ → Finset α} {b n : ℕ}
    {xs} (h : xs ∈ assignments S b n) : ∀ x, xs.count x ≤ b := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := by simpa [assignments] using h
    simp [this]
  | succ n ih =>
    obtain ⟨ys,hy,hx⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    have hc := (Finset.mem_filter.mp ha).2
    intro x
    by_cases hxa : x = a
    · subst x
      simp
      omega
    · simpa [List.count_cons, hxa, Ne.symm hxa] using ih hy x

theorem many_assignments {α : Type*} [DecidableEq α] (S : ℕ → Finset α) (b r n : ℕ)
    (hb : 0 < b) (hS : ∀ i<n, r + i/b ≤ (S i).card) :
    r^n ≤ (assignments S b n).card := by
  induction n with
  | zero => simp [assignments]
  | succ n ih =>
    let F (xs : List α) := ((S n).filter fun x => xs.count x < b).image fun x => x::xs
    have hdis : ((assignments S b n : Finset (List α)) : Set (List α)).PairwiseDisjoint F := by
      intro xs _ ys _ hne
      refine Finset.disjoint_left.mpr ?_
      intro ls hl hr
      obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨_,_,he⟩ := Finset.mem_image.mp hr
      exact hne (List.cons.inj he).2.symm
    have hc (xs : List α) (hx : xs ∈ assignments S b n) : r ≤ (F xs).card := by
      rw [show (F xs).card = _ from Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).1)]
      apply room _ _ _ _ hb
      rw [assignment_length hx]
      exact hS n (by omega)
    rw [pow_succ, assignments, Finset.card_biUnion hdis]
    calc
      _ ≤ (assignments S b n).card * r :=
        Nat.mul_le_mul_right r (ih fun i hi => hS i (by omega))
      _ = ∑ _xs ∈ assignments S b n, r := by simp
      _ ≤ _ := Finset.sum_le_sum hc

#print axioms many_assignments
end Erdos824Greedy
