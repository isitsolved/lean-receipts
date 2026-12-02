import ParityProof.Grid37Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block37_240 : masks37L_240.all row37 = true := by decide +kernel
theorem block37_252 : masks37L_252.all row37 = true := by decide +kernel
theorem block37_264 : masks37L_264.all row37 = true := by decide +kernel
theorem block37_276 : masks37L_276.all row37 = true := by decide +kernel
theorem block37_288 : masks37L_288.all row37 = true := by decide +kernel
end ParityPalettes
