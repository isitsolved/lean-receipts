import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.List.Chain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace FactorialThresholds
open Finset
def Fits (n m : ℕ) : Prop := ∃ xs : List ℕ, xs.Nodup ∧ (∀ x ∈ xs, n<x ∧ x≤m) ∧ xs.prod=n.factorial

theorem of_checked (n m : ℕ) (xs : List ℕ)
    (h : xs.IsChain (· < ·) ∧ xs.all (fun x => decide (n<x ∧ x≤m)) ∧ xs.prod=n.factorial) : Fits n m := by
  refine ⟨xs,?_,?_,h.2.2⟩
  · exact h.1.pairwise.imp (fun e => Nat.ne_of_lt e)
  · simpa only [List.all_eq_true,decide_eq_true_eq] using h.2.1

theorem fits_mono {n m k : ℕ} (h : Fits n m) (hm : m≤k) : Fits n k := by
  obtain ⟨xs,hx,hr,hf⟩ := h
  exact ⟨xs,hx,fun a ha => ⟨(hr a ha).1,(hr a ha).2.trans hm⟩,hf⟩

/-- The selected factors multiply to the target iff the complementary subset
accounts exactly for the surplus. Positivity allows cancellation. -/
theorem complement (A : Finset ℕ) (positive : ∀ a ∈ A, 0<a) (target : ℕ) :
    (∃ S ⊆ A, ∏ a ∈ S, a = target) ↔
    (∃ O ⊆ A, target * ∏ a ∈ O, a = ∏ a ∈ A, a) := by
  constructor
  · rintro ⟨S,sub,rfl⟩
    refine ⟨A \ S,sdiff_subset,?_⟩
    rw [Nat.mul_comm]
    exact Finset.prod_sdiff sub
  · rintro ⟨O,sub,h⟩
    refine ⟨A \ O,sdiff_subset,?_⟩
    have pos : 0 < ∏ a ∈ O, a := Finset.prod_pos (fun i hi => positive i (sub hi))
    have same : (∏ a ∈ A \ O, a) * (∏ a ∈ O, a) = target * (∏ a ∈ O, a) :=
      (prod_sdiff sub).trans h.symm
    exact Nat.eq_of_mul_eq_mul_right pos same

/-- Real-arithmetic conclusion of the explicit large-n shortage argument. -/
theorem shortage_arithmetic {n L k demand supply : ℝ} (pos : 0<L) (scale : 2200*L^2<n)
    (short : 20*k*L≤n) (needs : 31*n<400*demand*L)
    (available : supply≤3/2*k+11/2*L) : supply<demand := by
  have multiplied := mul_le_mul_of_nonneg_right available pos.le
  by_contra! h
  have opposite := mul_le_mul_of_nonneg_right h pos.le
  nlinarith

#print axioms complement
#print axioms shortage_arithmetic
end FactorialThresholds
