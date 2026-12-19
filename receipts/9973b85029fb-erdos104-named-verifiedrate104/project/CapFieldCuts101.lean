import CapSeedLine101
import CapGermField101
import CapDetector101

namespace CapFieldCuts101
open CapScaleVal101 CapLineTest101 CapGermField101 CapDetector101 CapProtect101
open CapVal101 CapLift101 CapRef101 CapBits101
set_option autoImplicit false
noncomputable section
/-- The generating seed is the only field hypothesis. Its finite algebraic
extension and all its places are fixed before the deletion accuracy or
the finite window is chosen. The geometric hypotheses remain explicit. -/
theorem cuts (curves : ∀ P, 2≤P → ∃ N, CurveTail ℝ Ref P N)
    (aff : PhysicalAffine ℝ Ref) (K : IntermediateField ℚ G) (hK : K.FG) : Cuts K := by
  let : Algebra.EssFiniteType ℚ K := IntermediateField.essFiniteType_iff.mpr hK
  obtain ⟨L,hL,ψ,test⟩ := finite_test K
  intro N J hn hj
  obtain ⟨P,n₀,_,run⟩ := backed_map (ffScalars L) (ffResidue L) hn hj curves aff
  refine ⟨n₀,?_⟩
  intro W R X hw frame density witnesses
  obtain ⟨A,sub,loss,cycles⟩ := run ψ W R X hw frame density (witnesses P)
  refine ⟨A,sub,loss,?_⟩
  intro a z t path
  exact test z ((scalar_iff L _).mp (cycles path))
end
end CapFieldCuts101
#print axioms CapFieldCuts101.cuts
