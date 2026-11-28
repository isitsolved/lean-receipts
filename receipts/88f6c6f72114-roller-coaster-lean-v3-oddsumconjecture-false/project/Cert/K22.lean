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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7486 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_6_3_439 : ((ords6.drop 439).take 27).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_4587 : ((ords7.drop 4587).take 19).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1566 : ((ords7.drop 1566).take 33).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_4526 : ((ords7.drop 4526).take 21).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L994 : G994.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_318 : ((ords6.drop 318).take 3).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_53 : ((ords6.drop 53).take 11).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L648 : G648.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_46 : ((ords5.drop 46).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_134 : ((ords6.drop 134).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L549 : G549.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L101 : G101.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_2072 : ((ords7.drop 2072).take 1).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_96 : ((ords5.drop 96).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L784 : G784.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_255_key : (ords6.drop 255).take 1 = [[3, 1, 4, 5, 0, 2]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_3_9_1_val : lookupRaw [1, 2, 0] 9 = some 12369 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_255_val : lookupRaw [3, 1, 4, 5, 0, 2] 6 = some 9149 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_0_9 : tab 0 9 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_4_15 : tab 4 15 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_7_15 : tab 7 15 = 0 := by decide +kernel

end RC
