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
theorem S_7_4_2987 : ((ords7.drop 2987).take 9).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2670 : ((ords7.drop 2670).take 25).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_577 : ((ords6.drop 577).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2622 : ((ords7.drop 2622).take 19).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_4325 : ((ords7.drop 4325).take 23).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3503 : ((ords7.drop 3503).take 6).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3307 : ((ords7.drop 3307).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1026 : G1026.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E208 : expand 12 7 3 (mkSt [1, 2, 0]) 12369 = some (G26 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_37 : ((ords5.drop 37).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L320 : G320.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L276 : G276.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L436 : G436.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L383 : G383.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L791 : G791.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_273_key : (ords6.drop 273).take 1 = [[4, 1, 3, 5, 0, 2]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_4_8_20_val : lookupRaw [3, 0, 1, 2] 8 = some 11739 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_7_5_1218_val : lookupRaw [6, 5, 1, 3, 2, 0, 4] 5 = some 8253 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_1_14 : tab 1 14 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_6_0 : tab 6 0 = 0 := by decide +kernel

end RC
