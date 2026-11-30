import SignedCounting
import Mathlib.Logic.Function.Iterate

namespace SignedExample

private theorem transition_add (s : Signing) (g h : Finset V → ℕ) :
    transition s (g+h)=transition s g + transition s h := by
  funext U
  simp [transition, mul_add, Finset.sum_add_distrib]

private theorem iter_add (s : Signing) (j : ℕ) (g h : Finset V → ℕ) :
    (transition s)^[j] (g+h) = (transition s)^[j] g + (transition s)^[j] h := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply',ih,transition_add]

/-- A nonzero use of a new magnitude consumes a vertex. -/
theorem transition_vanishes (s : Signing) (g : Finset V → ℕ) (j : ℕ) (U : Finset V)
    (hj : U.card<j) : (transition s)^[j] g U = 0 := by
  induction j generalizing U with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    apply Finset.sum_eq_zero
    intro T hT
    obtain ⟨hTU,hNE⟩ := Finset.mem_filter.mp hT
    have sub := Finset.mem_powerset.mp hTU
    have hp := Finset.card_pos.mpr hNE
    have hle := Finset.card_le_card sub
    rw [ih (U\T) (by rw [Finset.card_sdiff_of_subset sub]; omega),mul_zero]

/-- Equality for the eight finite differences implies equality for every palette size. -/
theorem equal_all_sizes (s t : Signing) (odd : Bool) (U : Finset V)
    (h : ∀ j, j≤U.card → (transition s)^[j] (base odd) U = (transition t)^[j] (base odd) U)
    (m : ℕ) : count s odd m U = count t odd m U := by
  have H : ∀ m j : ℕ, (transition s)^[j] (count s odd m) U = (transition t)^[j] (count t odd m) U := by
    intro a
    induction a with
    | zero =>
      intro j; by_cases hj : j≤U.card
      · exact h j hj
      · rw [transition_vanishes _ _ _ _ (by omega),transition_vanishes t _ _ _ (by omega)]
    | succ m ih =>
      intro j
      have recurEq (v : Signing) : count v odd (m+1) = count v odd m + transition v (count v odd m) := rfl
      rw [recurEq s,recurEq t,iter_add,iter_add]
      change (transition s)^[j] (count s odd m) U + (transition s)^[j+1] (count s odd m) U =
        (transition t)^[j] (count t odd m) U + (transition t)^[j+1] (count t odd m) U
      rw [ih j, ih (j+1)]
  exact H m 0

end SignedExample
