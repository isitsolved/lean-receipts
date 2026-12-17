import RootGraphHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def cutPairs_3 : List (Nat × Nat) := [(1, 15), (3, 10), (3, 13), (4, 9), (4, 11), (7, 11), (8, 10), (9, 11)]
theorem rootGraph_3_ok : cutPairs_3.all (fun p => checkCutPairFast p.1 p.2) = true := by decide +kernel

end SubsetSums153
