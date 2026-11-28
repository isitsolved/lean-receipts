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
theorem S_7_2_4591 : ((ords7.drop 4591).take 76).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1002 : G1002.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L170 : G170.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_5_7 : ((ords4.drop 7).take 8).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L933 : G933.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E164 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (3, 0), (7, 0), (11, 0)] 263705 = some (G224 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L610 : G610.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L409 : G409.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_91 : ((ords5.drop 91).take 3).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L95 : G95.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_6_20 : ((ords4.drop 20).take 4).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E84 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (1, 0), (11, 672), (7, 32), (5, 0), (9, 0)] 253273 = some (G725 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1032 : G1032.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L330 : G330.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L588 : G588.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_1_11_0_val : lookupRaw [0] 11 = some 13106 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_3_9_1_key : (ords3.drop 1).take 1 = [[1, 2, 0]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_177_val : lookupRaw [1, 3, 2, 5, 0, 4] 6 = some 8972 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_0_7 : tab 0 7 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_4_10 : tab 4 10 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_7_10 : tab 7 10 = 0 := by decide +kernel

end RC
