import AdjError
import AdjExceptions
import AdjCorners
import AdjToSimple

namespace Blockwise
open Filter
noncomputable section

/-- Simple permutations have density exp(-2)(1-4/n) + O(n^(-2)). -/
theorem simple_prob : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    |((simples n).card:ℝ)/(n.factorial:ℝ) - Real.exp (-2)*(1 - 4/(n:ℝ))| ≤ C/(n:ℝ)^2 :=
  AdjEstimate.toSimple (fun n => ((freeSet n).card:ℝ)) (fun n => ((cornersFree n).card:ℝ))
    (fun n => ((simples n).card:ℝ)) AdjProb.free_estimate cornersEstimate simple_error

#print axioms simple_prob
end
end Blockwise

