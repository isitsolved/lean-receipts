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
theorem S_6_4_548 : ((ords6.drop 548).take 13).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2037 : ((ords7.drop 2037).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L408 : G408.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1764 : ((ords7.drop 1764).take 22).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3391 : ((ords7.drop 3391).take 47).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4843 : ((ords7.drop 4843).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3042 : ((ords7.drop 3042).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_257 : ((ords6.drop 257).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_2021 : ((ords7.drop 2021).take 2).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L300 : G300.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1226 : ((ords7.drop 1226).take 1).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L370 : G370.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L728 : G728.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E206 : expand 17 3 6 [(4, 15), (0, 0), (2, 2), (1, 0), (3, 0), (5, 0)] 563417 = some (G28 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_2_671 : ((ords6.drop 671).take 49).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_2_10_0_key : (ords2.drop 0).take 1 = [[1, 0]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_3_9_5_val : lookupRaw [0, 1, 2] 9 = some 12763 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_273_val : lookupRaw [4, 1, 3, 5, 0, 2] 6 = some 9146 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_0_13 : tab 0 13 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_5_10 : tab 5 10 = 0 := by decide +kernel

end RC
