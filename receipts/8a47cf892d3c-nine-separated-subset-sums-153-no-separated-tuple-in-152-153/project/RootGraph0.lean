import RootGraphHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def cutPairs_0 : List (Nat × Nat) := [(2, 10), (3, 6), (3, 12), (4, 7), (7, 15), (9, 13), (10, 12)]
theorem rootGraph_0_ok : cutPairs_0.all (fun p => checkCutPairFast p.1 p.2) = true := by decide +kernel

end SubsetSums153
