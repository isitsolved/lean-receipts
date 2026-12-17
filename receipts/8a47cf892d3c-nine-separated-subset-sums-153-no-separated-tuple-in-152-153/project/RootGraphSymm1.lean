import RootGraphSymmHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def symmPairs_1 : List (Nat × Nat) := [(0, 2), (0, 10), (1, 4), (1, 12), (2, 7), (2, 15), (3, 11), (4, 8), (5, 6), (5, 14), (6, 13), (7, 13), (8, 14), (10, 11), (11, 15)]
theorem rootGraphSymm_1_ok : symmPairs_1.all (fun p => checkSymmPair p.1 p.2) = true := by decide +kernel

end SubsetSums153
