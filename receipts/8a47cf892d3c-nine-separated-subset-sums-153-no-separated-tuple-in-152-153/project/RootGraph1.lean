import RootGraphHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def cutPairs_1 : List (Nat × Nat) := [(0, 6), (0, 9), (1, 11), (5, 6), (5, 12), (6, 12), (6, 15), (8, 13), (13, 15)]
theorem rootGraph_1_ok : cutPairs_1.all (fun p => checkCutPairFast p.1 p.2) = true := by decide +kernel

end SubsetSums153
