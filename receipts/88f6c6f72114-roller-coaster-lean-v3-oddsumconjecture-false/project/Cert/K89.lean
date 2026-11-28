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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7485 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_4_3744 : ((ords7.drop 3744).take 11).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1064 : ((ords7.drop 1064).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L931 : G931.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L655 : G655.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_111 : ((ords5.drop 111).take 4).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_662 : ((ords7.drop 662).take 36).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3755 : ((ords7.drop 3755).take 11).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E168 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (11, 136), (3, 0), (7, 0)] 259481 = some (G219 ++ (G220 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4301 : ((ords7.drop 4301).take 19).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1053 : G1053.all (fun x => search 11 (11 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_5_62 : ((ords5.drop 62).take 7).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L515 : G515.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L746 : G746.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L294 : G294.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E228 : expand 12 4 6 (mkSt [4, 1, 3, 0, 5, 2]) 9208 = some (G5 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_1_1_0 : ((ords1.drop 0).take 1).all (checkEntry 1) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_2_10_0_val : lookupRaw [1, 0] 10 = some 13106 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_5_7_19_key : (ords5.drop 19).take 1 = [[2, 1, 0, 3, 4]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem ords_eq_2 : allOrds 2 = ords2 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_2_12 : tab 2 12 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_6_9 : tab 6 9 = 0 := by decide +kernel

end RC
