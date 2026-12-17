import RootGraphHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def cutPairs_2 : List (Nat × Nat) := [(1, 12), (2, 6), (2, 9), (3, 8), (3, 11), (4, 10), (5, 13), (7, 14)]
theorem rootGraph_2_ok : cutPairs_2.all (fun p => checkCutPairFast p.1 p.2) = true := by decide +kernel

end SubsetSums153
