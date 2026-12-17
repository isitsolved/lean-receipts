import RootGraphSymmHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def symmPairs_4 : List (Nat × Nat) := [(0, 5), (0, 13), (1, 7), (1, 15), (2, 10), (3, 6), (3, 14), (4, 11), (5, 9), (6, 8), (7, 8), (8, 9), (9, 11), (10, 14), (12, 15)]
theorem rootGraphSymm_4_ok : symmPairs_4.all (fun p => checkSymmPair p.1 p.2) = true := by decide +kernel

end SubsetSums153
