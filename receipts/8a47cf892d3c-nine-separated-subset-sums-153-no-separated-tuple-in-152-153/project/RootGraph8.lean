import RootGraphHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def cutPairs_8 : List (Nat × Nat) := [(0, 11), (0, 13), (2, 12), (2, 15), (5, 8), (5, 14), (8, 11)]
theorem rootGraph_8_ok : cutPairs_8.all (fun p => checkCutPairFast p.1 p.2) = true := by decide +kernel

end SubsetSums153
