import RootGraphHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def cutPairs_4 : List (Nat × Nat) := [(5, 11), (5, 15), (7, 10), (9, 10), (9, 12), (9, 15), (12, 13), (12, 15)]
theorem rootGraph_4_ok : cutPairs_4.all (fun p => checkCutPairFast p.1 p.2) = true := by decide +kernel

end SubsetSums153
