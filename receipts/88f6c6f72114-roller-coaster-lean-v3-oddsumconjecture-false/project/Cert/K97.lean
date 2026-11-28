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
theorem S_7_2_1449 : ((ords7.drop 1449).take 69).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_2_542 : ((ords7.drop 542).take 66).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L785 : G785.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1776 : ((ords7.drop 1776).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_983 : ((ords7.drop 983).take 31).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L123 : G123.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L518 : G518.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L321 : G321.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_243 : ((ords6.drop 243).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E58 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (7, 34), (1, 0), (5, 0), (9, 0)] 253081 = some (G795 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_80 : ((ords5.drop 80).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L800 : G800.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L924 : G924.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L379 : G379.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L88 : G88.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_1_2_0 : ((ords1.drop 0).take 1).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_2_15_0 : ((ords2.drop 0).take 1).all (checkEntry 15) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_5_7_40_val : lookupRaw [4, 3, 1, 0, 2] 7 = some 11020 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem ords_len_4 : ords4.length = 24 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_3_0 : tab 3 0 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_6_12 : tab 6 12 = 0 := by decide +kernel

end RC
