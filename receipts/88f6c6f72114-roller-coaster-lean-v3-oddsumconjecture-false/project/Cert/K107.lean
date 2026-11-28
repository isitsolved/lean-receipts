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
theorem S_7_4_4604 : ((ords7.drop 4604).take 55).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_2_3197 : ((ords7.drop 3197).take 66).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L552 : G552.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L686 : G686.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L80 : G80.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_251 : ((ords6.drop 251).take 11).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2337 : ((ords7.drop 2337).take 36).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L110 : G110.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L910 : G910.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_144 : ((ords6.drop 144).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_528 : ((ords6.drop 528).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L398 : G398.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_265 : ((ords6.drop 265).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L253 : G253.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L585 : G585.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_1_11_0_key : (ords1.drop 0).take 1 = [[0]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_3_9_0_val : lookupRaw [2, 1, 0] 9 = some 12763 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_5_7_79_val : lookupRaw [2, 0, 1, 3, 4] 7 = some 11020 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_0_4 : tab 0 4 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_3_15 : tab 3 15 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_7_7 : tab 7 7 = 0 := by decide +kernel

end RC
