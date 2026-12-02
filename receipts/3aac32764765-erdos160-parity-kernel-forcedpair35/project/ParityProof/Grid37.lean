import ParityProof.Grid37G0
import ParityProof.Grid37G60
import ParityProof.Grid37G120
import ParityProof.Grid37G180
import ParityProof.Grid37G240
import ParityProof.Grid37G300
import ParityProof.Grid37G360
import ParityProof.Grid37G420
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem table37Kernel : incompatible37 = true := by
  unfold incompatible37
  rw [mapped37L, mapped37R]
  change complete37L.all row37 = true
  simp only [complete37L, List.all_append, block37_0, block37_12, block37_24, block37_36, block37_48, block37_60, block37_72, block37_84, block37_96, block37_108, block37_120, block37_132, block37_144, block37_156, block37_168, block37_180, block37_192, block37_204, block37_216, block37_228, block37_240, block37_252, block37_264, block37_276, block37_288, block37_300, block37_312, block37_324, block37_336, block37_348, block37_360, block37_372, block37_384, block37_396, block37_408, block37_420, List.all_nil, Bool.and_self]
end ParityPalettes
