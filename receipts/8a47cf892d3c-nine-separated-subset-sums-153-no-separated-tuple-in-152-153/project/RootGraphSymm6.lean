import RootGraphSymmHelper
namespace SubsetSums153
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def symmPairs_6 : List (Nat × Nat) := [(0, 7), (0, 15), (1, 9), (2, 4), (2, 12), (3, 8), (4, 5), (4, 13), (5, 11), (6, 10), (7, 10), (8, 11), (9, 13), (11, 12), (13, 15)]
theorem rootGraphSymm_6_ok : symmPairs_6.all (fun p => checkSymmPair p.1 p.2) = true := by decide +kernel

end SubsetSums153
