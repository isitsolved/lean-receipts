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
theorem S_6_5_621 : ((ords6.drop 621).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_2_88 : ((ords6.drop 88).take 83).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L555 : G555.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3968 : ((ords7.drop 3968).take 29).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_740 : ((ords7.drop 740).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L106 : G106.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L149 : G149.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L283 : G283.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L93 : G93.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L668 : G668.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L102 : G102.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L798 : G798.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E161 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (11, 138), (1, 0), (3, 0), (7, 0)] 259385 = some (G227 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L206 : G206.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_24 : ((ords5.drop 24).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_2_10_1_key : (ords2.drop 1).take 1 = [[0, 1]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_5_7_19_val : lookupRaw [2, 1, 0, 3, 4] 7 = some 10970 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem ords_len_2 : ords2.length = 2 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_2_13 : tab 2 13 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_6_10 : tab 6 10 = 0 := by decide +kernel

end RC
