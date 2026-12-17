import RootGraphSymmHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def symmPairs_5 : List (Nat × Nat) := [(0, 6), (0, 14), (1, 8), (2, 3), (2, 11), (3, 7), (3, 15), (4, 12), (5, 10), (6, 9), (7, 9), (8, 10), (9, 12), (10, 15), (13, 14)]
theorem rootGraphSymm_5_ok : symmPairs_5.all (fun p => checkSymmPair p.1 p.2) = true := by decide +kernel

end SubsetSums153
