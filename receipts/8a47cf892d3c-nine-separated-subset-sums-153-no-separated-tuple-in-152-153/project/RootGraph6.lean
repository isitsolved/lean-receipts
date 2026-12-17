import RootGraphHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def cutPairs_6 : List (Nat × Nat) := [(0, 8), (0, 10), (2, 13), (2, 14), (4, 12), (5, 10), (6, 14)]
theorem rootGraph_6_ok : cutPairs_6.all (fun p => checkCutPairFast p.1 p.2) = true := by decide +kernel

end SubsetSums153
