import RootGraphSymmHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def symmPairs_2 : List (Nat × Nat) := [(0, 3), (0, 11), (1, 5), (1, 13), (2, 8), (3, 4), (3, 12), (4, 9), (5, 7), (5, 15), (6, 14), (7, 14), (8, 15), (10, 12), (12, 13)]
theorem rootGraphSymm_2_ok : symmPairs_2.all (fun p => checkSymmPair p.1 p.2) = true := by decide +kernel

end SubsetSums153
