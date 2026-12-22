import Mathlib

/-! Definitions used to state the results, extracted from the original problem registry. -/
open Filter Set
open scoped Topology
noncomputable section
namespace UnsolvedTargets

namespace Infrared

def evenExpansion (f c : ℕ → ℝ) : Prop :=
  ∀ h : ℕ, Tendsto (fun N : ℕ => (N:ℝ)^(2*h) *
    (f N - ∑ j ∈ Finset.range (h+1), c j / (N:ℝ)^(2*j))) atTop (𝓝 0)

end Infrared

end UnsolvedTargets
end
