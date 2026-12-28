import Permutations

/-! Adjacent-position events for blockwise-simple permutations. -/

open Finset
noncomputable section
namespace Blockwise

def Hit {n : ℕ} (π : P n) (i : ℕ) : Prop :=
  ∃ a b : Fin n, a.val=i ∧ b.val=i+1 ∧
    ((π a).val+1=(π b).val ∨ (π b).val+1=(π a).val)

def runsPairs (S : Finset ℕ) : ℕ := (S.filter (fun i => i+1 ∈ S)).card

def hitCount (n : ℕ) (S : Finset ℕ) : ℕ := by
  classical
  exact (univ.filter fun π : P n => ∀ i ∈ S, Hit π i).card

end Blockwise
end

