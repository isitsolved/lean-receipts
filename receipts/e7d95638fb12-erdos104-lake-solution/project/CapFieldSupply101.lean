import CapEvery101
import CapFieldCuts101

namespace CapFieldSupply101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101 CapWord101
  CapChart101 CapDefects101 CapReturn101 CapVal101 CapQuad101
  CapChosen101 CapCircuit101 CapProtect101 CapDetector101 CapAtlasAD101
  CapWide101 CapEvery101 Classical
variable {V I : Type}

def Curves := ∀ P, 2≤P → ∃ N, CurveTail ℝ Ref P N
def Affine := PhysicalAffine ℝ Ref

theorem arithmetic (hc : Curves) (ha : Affine) : Arithmetic := CapFieldCuts101.cuts hc ha

theorem supply (hn : CapRank101.PositiveRoots ℝ) (ha : Accumulates ℝ)
    (hc : CapOrder101.Complete ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : CapSupply101.Original V I ℝ, n ≤ o.s.length ∧
      δ*(cnt ℝ o.s.length*cnt ℝ o.s.length) ≤ cnt ℝ o.lines.length)
    (curves : Curves) (aff : Affine) :
    ∃ (F : Series V I ℝ) (d q : ℕ), Supply F d q :=
  CapEvery101.from_large hn ha hc hδ hδ' large (arithmetic curves aff)

end
end CapFieldSupply101

#print axioms CapFieldSupply101.arithmetic
#print axioms CapFieldSupply101.supply
