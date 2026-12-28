import AdjDefs
import Mathlib.Data.Real.Basic

namespace Blockwise
open Finset
open scoped Classical
noncomputable section

def freeSet (n : ℕ) := univ.filter (fun π : P n => ∀ i ∈ range (n-1), ¬ Hit π i)

def cornersFree (n : ℕ) := (freeSet n).filter (fun π => ∀ i : Fin n,
  (i.val=0 ∨ i.val+1=n) → (π i).val ≠ 0 ∧ (π i).val+1 ≠ n)

def Q (n : ℕ) := ((freeSet n).card:ℝ) / (n.factorial:ℝ)

end
end Blockwise

