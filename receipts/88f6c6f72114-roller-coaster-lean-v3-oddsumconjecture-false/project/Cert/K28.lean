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
theorem S_6_6_282 : ((ords6.drop 282).take 3).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_63 : ((ords5.drop 63).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2706 : ((ords7.drop 2706).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L262 : G262.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2802 : ((ords7.drop 2802).take 19).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_3_674 : ((ords6.drop 674).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_4017 : ((ords7.drop 4017).take 38).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L242 : G242.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L615 : G615.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L504 : G504.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L825 : G825.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L394 : G394.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E181 : expand 17 4 9 [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (1, 0), (5, 8), (3, 0)] 398297 = some (G149 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_425 : ((ords6.drop 425).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_3_8_5 : ((ords3.drop 5).take 1).all (checkEntry 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_2_0_0 : ((ords2.drop 0).take 2).all (checkEntry 0) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_3_9_4_val : lookupRaw [0, 2, 1] 9 = some 12369 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_263_val : lookupRaw [3, 1, 0, 4, 2, 5] 6 = some 9482 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_0_11 : tab 0 11 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_5_8 : tab 5 8 = 0 := by decide +kernel

end RC
