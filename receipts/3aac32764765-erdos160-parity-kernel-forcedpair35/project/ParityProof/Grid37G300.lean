import ParityProof.Grid37Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block37_300 : masks37L_300.all row37 = true := by decide +kernel
theorem block37_312 : masks37L_312.all row37 = true := by decide +kernel
theorem block37_324 : masks37L_324.all row37 = true := by decide +kernel
theorem block37_336 : masks37L_336.all row37 = true := by decide +kernel
theorem block37_348 : masks37L_348.all row37 = true := by decide +kernel
end ParityPalettes
