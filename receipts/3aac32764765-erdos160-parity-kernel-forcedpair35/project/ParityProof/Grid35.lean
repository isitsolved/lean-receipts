import ParityProof.Grid35G0
import ParityProof.Grid35G60
import ParityProof.Grid35G120
import ParityProof.Grid35G180
import ParityProof.Grid35G240
import ParityProof.Grid35G300
import ParityProof.Grid35G360
import ParityProof.Grid35G420
import ParityProof.Grid35G480
import ParityProof.Grid35G540
import ParityProof.Grid35G600
import ParityProof.Grid35G660
import ParityProof.Grid35G720
import ParityProof.Grid35G780
import ParityProof.Grid35G840
import ParityProof.Grid35G900
import ParityProof.Grid35G960
import ParityProof.Grid35G1020
import ParityProof.Grid35G1080
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem table35Kernel : incompatible35 = true := by
  unfold incompatible35
  rw [mapped35L, mapped35R]
  change complete35L.all row35 = true
  simp only [complete35L, List.all_append, block35_0, block35_12, block35_24, block35_36, block35_48, block35_60, block35_72, block35_84, block35_96, block35_108, block35_120, block35_132, block35_144, block35_156, block35_168, block35_180, block35_192, block35_204, block35_216, block35_228, block35_240, block35_252, block35_264, block35_276, block35_288, block35_300, block35_312, block35_324, block35_336, block35_348, block35_360, block35_372, block35_384, block35_396, block35_408, block35_420, block35_432, block35_444, block35_456, block35_468, block35_480, block35_492, block35_504, block35_516, block35_528, block35_540, block35_552, block35_564, block35_576, block35_588, block35_600, block35_612, block35_624, block35_636, block35_648, block35_660, block35_672, block35_684, block35_696, block35_708, block35_720, block35_732, block35_744, block35_756, block35_768, block35_780, block35_792, block35_804, block35_816, block35_828, block35_840, block35_852, block35_864, block35_876, block35_888, block35_900, block35_912, block35_924, block35_936, block35_948, block35_960, block35_972, block35_984, block35_996, block35_1008, block35_1020, block35_1032, block35_1044, block35_1056, block35_1068, block35_1080, block35_1092, block35_1104, block35_1116, block35_1128, List.all_nil, Bool.and_self]
end ParityPalettes
