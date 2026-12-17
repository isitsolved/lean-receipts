import RootGraphHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def cutPairs_7 : List (Nat × Nat) := [(0, 14), (0, 15), (1, 8), (6, 8), (6, 9), (10, 11), (10, 15), (11, 13)]
theorem rootGraph_7_ok : cutPairs_7.all (fun p => checkCutPairFast p.1 p.2) = true := by decide +kernel

end SubsetSums153
