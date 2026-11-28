import Cert.Ords
import Cert.Data0
import Cert.Data1
import Cert.Data2
import Cert.Data3
import Cert.Data4
import Cert.Data5
import Cert.Data6
import Cert.Data7

set_option Elab.async false

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7591 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem L1006 : G1006.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L977 : G977.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4343 : ((ords7.drop 4343).take 36).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L874 : G874.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_211 : ((ords7.drop 211).take 22).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1732 : ((ords7.drop 1732).take 14).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3538 : ((ords7.drop 3538).take 9).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L130 : G130.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E155 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (11, 136), (3, 0), (7, 0)] 257401 = some (G277 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_298 : ((ords6.drop 298).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E112 : expand 17 3 6 [(4, 15), (2, 3), (0, 0), (5, 10), (1, 0), (3, 0)] 540889 = some (G634 ++ (G635 ++ (G636 ++ (G637 ++ (G638 ++ (G639 ++ (G640 ++ (G641 ++ (G642 ++ (G643 ++ (G644 ++ (G645 ++ (G646 ++ (G647 ++ (G648 ++ (G649 ++ (G650 ++ (G651 ++ (G652 ++ (G653 ++ (G654 ++ (G655 ++ (G656 ++ (G657 ++ [])))))))))))))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L828 : G828.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L499 : G499.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_105 : ((ords5.drop 105).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L443 : G443.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L81 : G81.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
