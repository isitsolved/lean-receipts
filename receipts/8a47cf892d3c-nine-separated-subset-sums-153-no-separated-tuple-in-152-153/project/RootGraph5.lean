import RootGraphHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def cutPairs_5 : List (Nat × Nat) := [(1, 6), (1, 7), (1, 9), (1, 13), (2, 8), (6, 10), (7, 13), (9, 14), (11, 15), (12, 14)]
theorem rootGraph_5_ok : cutPairs_5.all (fun p => checkCutPairFast p.1 p.2) = true := by decide +kernel

end SubsetSums153
