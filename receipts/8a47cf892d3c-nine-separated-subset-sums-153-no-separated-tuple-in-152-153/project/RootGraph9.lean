import RootGraphHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def cutPairs_9 : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (0, 12), (1, 2), (1, 3), (1, 4), (1, 5), (1, 10), (2, 3), (2, 4), (2, 5), (2, 7), (3, 4), (3, 5), (3, 7), (3, 14), (3, 15), (4, 5), (4, 8), (4, 13), (4, 15), (6, 7), (10, 13), (10, 14), (13, 14)]
theorem rootGraph_9_ok : cutPairs_9.all (fun p => checkCutPairFast p.1 p.2) = true := by decide +kernel

end SubsetSums153
