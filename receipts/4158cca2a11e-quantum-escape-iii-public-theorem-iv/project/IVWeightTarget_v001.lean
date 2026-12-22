module
public import H1All_v001
public import IVCauchy_v001
@[expose] public section
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78 AndersonAC.S2 AndersonAC.SolS2
open AndersonAC.S9 AndersonAC.SolS9 OAI.Anderson
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace IV
variable {d m : ℕ}

namespace Trace
variable (R : Trace d m)

/-- The actual diagonal weight at a fixed energy. -/
def weight (l η : ℝ) (i : OAI.Anderson.Torus d m) (ω : R.Ω) :=
  scalarQ (periodicHamiltonian l (trueConfig ω)) R.E η i

/-- No restriction on later success, removal or the final mask. -/
def Weighted (l : ℝ) : Prop :=
  ∀ j, R.P.n₀ < j → j ≤ m/2 → ∀ i, ∀ t : ℝ, 0 < t →
    Integrable (R.weight l t i) R.μ ∧
    (∀ ω, 0 ≤ R.weight l t i ω) ∧
    (∫ ω in R.nearPending j i, R.weight l t i ω ∂R.μ) ≤
      Real.pi * 2^j * R.μ.real (R.nearPending j i)

end Trace
end IV
