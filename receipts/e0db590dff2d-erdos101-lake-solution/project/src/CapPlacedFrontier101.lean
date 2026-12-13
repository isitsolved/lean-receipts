import CapAbsPlaces101
import CapJoint101
namespace CapPlacedFrontier101
open Filter Classical
noncomputable section

open CapFieldSupply101 CapAbsPlaces101 CapWide101

theorem joint (aff : Affine) : CapFrontier101.Residue family := by
  intro k hu V I F t ν L M d q b r S T B
  let _ := k.property
  exact CapJoint101.joint_number aff S T B hu

theorem from_large {V I : Type} (hn : CapRank101.PositiveRoots ℝ) (ha : Accumulates ℝ)
    (hc : CapOrder101.Complete ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : CapSupply101.Original V I ℝ, n ≤ o.s.length ∧
      δ*(cnt ℝ o.s.length*cnt ℝ o.s.length) ≤ cnt ℝ o.lines.length)
    (curves : Curves) (aff : Affine) (hs : Sparse) : False :=
  CapAbsPlaces101.from_large hn ha hc hδ hδ' large curves aff (joint aff) hs


end
end CapPlacedFrontier101
#print axioms CapPlacedFrontier101.joint
#print axioms CapPlacedFrontier101.from_large
