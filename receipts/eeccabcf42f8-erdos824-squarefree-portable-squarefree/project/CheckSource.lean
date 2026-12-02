import Erdos824.Squarefree

-- Definition and proposition from Formal Conjectures commit
-- 2ece089890530525e884784c41edb16a08e065e4, ErdosProblems/824.lean.
open Filter
open scoped ArithmeticFunction.sigma
namespace IndependentSource824

noncomputable def hSquarefree (x : ℕ) : ℕ :=
  ((Finset.Ico 1 x ×ˢ Finset.Ico 1 x).filter fun (a, b) ↦
    a < b ∧ Squarefree a ∧ Squarefree b ∧ σ 1 a = σ 1 b).card

example : hSquarefree = Erdos824.hSquarefree := rfl

theorem checked :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, (x : ℝ) ^ (2 - ε) < (hSquarefree x : ℝ) := Erdos824.erdos_824.variants.squarefree

#print axioms IndependentSource824.checked
end IndependentSource824
