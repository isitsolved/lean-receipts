import ParityProof.Grid37Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block37_420 : masks37L_420.all row37 = true := by decide +kernel
end ParityPalettes
