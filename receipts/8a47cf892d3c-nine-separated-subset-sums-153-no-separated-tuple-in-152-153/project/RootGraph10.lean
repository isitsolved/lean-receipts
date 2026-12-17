import RootGraphHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def cutPairs_10 : List (Nat × Nat) := [(2, 11), (4, 14), (5, 7), (6, 11), (6, 13), (7, 12), (8, 14), (11, 12), (11, 14), (14, 15)]
theorem rootGraph_10_ok : cutPairs_10.all (fun p => checkCutPairFast p.1 p.2) = true := by decide +kernel

end SubsetSums153
