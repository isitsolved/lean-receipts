import RootGraphSymmHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def symmPairs_3 : List (Nat × Nat) := [(0, 4), (0, 12), (1, 6), (1, 14), (2, 9), (3, 5), (3, 13), (4, 10), (5, 8), (6, 7), (6, 15), (7, 15), (9, 10), (10, 13), (12, 14)]
theorem rootGraphSymm_3_ok : symmPairs_3.all (fun p => checkSymmPair p.1 p.2) = true := by decide +kernel

end SubsetSums153
