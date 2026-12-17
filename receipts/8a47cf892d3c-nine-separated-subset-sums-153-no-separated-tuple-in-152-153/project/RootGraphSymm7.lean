import RootGraphSymmHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def symmPairs_7 : List (Nat × Nat) := [(0, 8), (1, 2), (1, 10), (2, 5), (2, 13), (3, 9), (4, 6), (4, 14), (5, 12), (6, 11), (7, 11), (8, 12), (9, 14), (11, 13), (14, 15)]
theorem rootGraphSymm_7_ok : symmPairs_7.all (fun p => checkSymmPair p.1 p.2) = true := by decide +kernel

end SubsetSums153
