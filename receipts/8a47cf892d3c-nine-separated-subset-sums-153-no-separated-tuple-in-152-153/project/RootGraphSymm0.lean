import RootGraphSymmHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def symmPairs_0 : List (Nat × Nat) := [(0, 1), (0, 9), (1, 3), (1, 11), (2, 6), (2, 14), (3, 10), (4, 7), (4, 15), (5, 13), (6, 12), (7, 12), (8, 13), (9, 15), (11, 14)]
theorem rootGraphSymm_0_ok : symmPairs_0.all (fun p => checkSymmPair p.1 p.2) = true := by decide +kernel

end SubsetSums153
