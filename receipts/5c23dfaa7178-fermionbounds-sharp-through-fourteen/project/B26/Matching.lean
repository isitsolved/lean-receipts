import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finsupp.Basic

/-! Counting bijections of two finite labelled sets by the sizes of their fibres. -/
namespace B26.Color
noncomputable section
open Finset

variable {σ ι κ : Type*}

def matching (f : ι → σ) (g : κ → σ) :
    {e : ι ≃ κ // ∀ i, g (e i) = f i} ≃
      (∀ s, {i // f i = s} ≃ {j // g j = s}) where
  toFun e s := Equiv.subtypeEquiv e.val (fun i => by rw [e.property i])
  invFun z := ⟨Equiv.ofFiberEquiv z, Equiv.ofFiberEquiv_map z⟩
  left_inv e := by
    apply Subtype.ext
    ext i
    rfl
  right_inv z := by
    funext s
    apply Equiv.ext
    rintro ⟨i, rfl⟩
    rfl

variable [DecidableEq σ] [Fintype ι] [Fintype κ]

def counts (f : ι → σ) : σ →₀ ℕ := ∑ i, Finsupp.single (f i) 1

lemma counts_eq (f : ι → σ) (s : σ) :
    counts f s = Fintype.card {i // f i = s} := by
  simp [counts, Finsupp.finsetSum_apply, Finsupp.single_apply, Fintype.card_subtype,
    sum_boole]

variable [Fintype σ] [DecidableEq ι] [DecidableEq κ]

def weight (a : σ →₀ ℕ) : ℕ := ∏ s, (a s).factorial

theorem matching_card (f : ι → σ) (g : κ → σ) :
    Fintype.card {e : ι ≃ κ // ∀ i, g (e i) = f i} =
      if counts f = counts g then weight (counts f) else 0 := by
  classical
  by_cases h : counts f = counts g
  · rw [if_pos h, Fintype.card_congr (matching f g), Fintype.card_pi, weight]
    refine prod_congr rfl fun s _ => ?_
    have he : Fintype.card {i // f i = s} = Fintype.card {j // g j = s} := by
      rw [← counts_eq, ← counts_eq, h]
    rw [counts_eq, Fintype.card_equiv (Fintype.equivOfCardEq he)]
  · rw [if_neg h, Fintype.card_eq_zero_iff]
    refine ⟨fun e => h ?_⟩
    ext s
    rw [counts_eq, counts_eq, Fintype.card_congr (matching f g e s)]

end
end B26.Color
