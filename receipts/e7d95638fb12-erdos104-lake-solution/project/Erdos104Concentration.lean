import Erdos104Expander
import Mathlib.Tactic.Linarith

/-! Select a single curve-supported role, or preserve the whole table when no role concentrates. -/

namespace Erdos104Expander
open Finset

/-- Pick a sequence of actual record subsets with fixed positive density and
uniformly vanishing single-curve fractions in two fixed roles. Distinct
degree budgets on the two sides are allowed; the geometric proof can
replace both by their max when it supplies `twoSparse`. -/
theorem select_sparse_roles {I E : Type} [DecidableEq E]
    (size : I → ℕ) (edges : I → Finset E)
    (curves : I → Fin 3 → ℕ → Set (Finset E))
    (subsetEdges : ∀ i r d A, A ∈ curves i r d → A ⊆ edges i)
    (δ : ℝ) (hδ : 0 < δ)
    (dense : ∀ n : ℕ, ∃ i : I, n ≤ size i ∧ δ * (size i : ℝ)^2 ≤ (edges i).card)
    (twoSparse : ∀ r s : Fin 3, r ≠ s → ∀ d k : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ i : I, N ≤ size i → ∀ A : Finset E, A ∈ curves i r d →
        ∀ B : Finset E, B ∈ curves i s k →
          ((A ∩ B).card : ℝ) ≤ ε * (size i : ℝ)^2) :
    ∃ δ' > 0, ∃ p : Fin 3, ∃ idx : ℕ → I, ∃ kept : ℕ → Finset E,
      (∀ n, n ≤ size (idx n) ∧ kept n ⊆ edges (idx n) ∧
        δ' * (size (idx n) : ℝ)^2 ≤ (kept n).card) ∧
      (∀ q : Fin 3, q ≠ p → ∀ d : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ n, N ≤ n → ∀ A : Finset E, A ∈ curves (idx n) q d →
          ((kept n ∩ A).card : ℝ) ≤ ε * (size (idx n) : ℝ)^2) := by
  classical
  by_cases h : ∃ (p : Fin 3) (d : ℕ) (δ' : ℝ), 0 < δ' ∧
    ∀ n : ℕ, ∃ (i : I) (A : Finset E), n ≤ size i ∧
      A ∈ curves i p d ∧ δ' * (size i : ℝ)^2 ≤ A.card
  · obtain ⟨p,d,δ',hδ',h⟩ := h
    choose idx kept hk using h
    refine ⟨δ',hδ',p,idx,kept,fun n => ⟨(hk n).1,subsetEdges _ _ _ _ (hk n).2.1,(hk n).2.2⟩,?_⟩
    intro q hqp k ε hε
    obtain ⟨N,hN⟩ := twoSparse p q (Ne.symm hqp) d k ε hε
    exact ⟨N,fun n hn A ha => hN _ (hn.trans (hk n).1) _ (hk n).2.1 _ ha⟩
  · choose idx hk using dense
    refine ⟨δ,hδ,0,idx,fun n => edges (idx n),fun n => ⟨(hk n).1,Subset.refl _,(hk n).2⟩,?_⟩
    intro q _ d ε hε
    have hN : ∃ N : ℕ, ∀ (i : I) (A : Finset E), N ≤ size i →
        A ∈ curves i q d → ((A.card : ℝ)) ≤ ε * (size i : ℝ)^2 := by
      by_contra! hh
      apply h
      exact ⟨q,d,ε,hε,fun n => by
        obtain ⟨i,A,hi,ha,hb⟩ := hh n
        exact ⟨i,A,hi,ha,hb.le⟩⟩
    obtain ⟨N,hN⟩ := hN
    refine ⟨N,fun n hn A ha => ?_⟩
    rw [inter_eq_right.mpr (subsetEdges _ _ _ _ ha)]
    exact hN _ _ (hn.trans (hk n).1) ha

end Erdos104Expander

#print axioms Erdos104Expander.select_sparse_roles
