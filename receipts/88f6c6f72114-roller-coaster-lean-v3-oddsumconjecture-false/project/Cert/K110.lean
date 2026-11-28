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
theorem L104 : G104.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L961 : G961.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3024 : ((ords7.drop 3024).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4529 : ((ords7.drop 4529).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2742 : ((ords7.drop 2742).take 21).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_5_97 : ((ords5.drop 97).take 7).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_0 : ((ords6.drop 0).take 22).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3843 : ((ords7.drop 3843).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_411 : ((ords6.drop 411).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L756 : G756.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_464 : ((ords6.drop 464).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_186 : ((ords6.drop 186).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L108 : G108.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L17 : G17.all (fun x => search 12 (12 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L404 : G404.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_279_key : (ords6.drop 279).take 1 = [[1, 4, 3, 5, 0, 2]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_5_7_100_val : lookupRaw [4, 3, 0, 1, 2] 7 = some 10970 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_0_5 : tab 0 5 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_4_0 : tab 4 0 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_7_8 : tab 7 8 = 0 := by decide +kernel

end RC
