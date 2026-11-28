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
theorem S_7_2_1180 : ((ords7.drop 1180).take 70).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_496 : ((ords7.drop 496).take 21).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L537 : G537.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L22 : G22.all (fun x => search 12 (12 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_4606 : ((ords7.drop 4606).take 43).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L441 : G441.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3912 : ((ords7.drop 3912).take 37).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_156 : ((ords6.drop 156).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L642 : G642.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E159 : expand 17 3 12 [(6, 63), (2, 3), (10, 955), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)] 257561 = some (G273 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1024 : ((ords7.drop 1024).take 2).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L551 : G551.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L620 : G620.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L154 : G154.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L871 : G871.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem ords_eq_3 : allOrds 3 = ords3 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_4_8_21_val : lookupRaw [0, 3, 1, 2] 8 = some 11570 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem ords_len_1 : ords1.length = 1 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_2_11 : tab 2 11 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_6_8 : tab 6 8 = 0 := by decide +kernel

end RC
