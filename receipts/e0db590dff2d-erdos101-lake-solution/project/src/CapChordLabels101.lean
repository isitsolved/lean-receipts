import CapChordData101

namespace CapChordLabels101
noncomputable section
open Classical Finset CapChordData101
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {ι : Type} {n J D : ℕ} {E F : Finset ι} {X Z P b : ι → ℂ} {Y : ℂ → ℂ}

def OnConic (E:Finset ι) (X Z:ι→ℂ) (Y:ℂ→ℂ) :=
  ∃a b c d e f:ℂ,(a≠0 ∨ b≠0 ∨ c≠0 ∨ d≠0 ∨ e≠0 ∨ f≠0) ∧
    ∀x∈E.image X ∪ E.image Z, a*x^2+b*x*Y x+c*(Y x)^2+d*x+e*Y x+f=0

end
end CapChordLabels101

