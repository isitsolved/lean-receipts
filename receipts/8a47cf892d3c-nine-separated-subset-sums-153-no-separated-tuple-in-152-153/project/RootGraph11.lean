import RootGraphHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def cutPairs_11 : List (Nat × Nat) := [(1, 14), (3, 9), (4, 6), (5, 9), (7, 8), (7, 9), (8, 9), (8, 12), (8, 15)]
theorem rootGraph_11_ok : cutPairs_11.all (fun p => checkCutPairFast p.1 p.2) = true := by decide +kernel

end SubsetSums153
