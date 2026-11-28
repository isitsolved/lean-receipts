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
theorem S_7_4_748 : ((ords7.drop 748).take 14).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_2_1740 : ((ords7.drop 1740).take 66).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4079 : ((ords7.drop 4079).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_864 : ((ords7.drop 864).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1947 : ((ords7.drop 1947).take 21).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L762 : G762.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L189 : G189.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_5_104 : ((ords5.drop 104).take 6).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L410 : G410.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_3_8_3 : ((ords3.drop 3).take 1).all (checkEntry 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L672 : G672.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_454 : ((ords6.drop 454).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L695 : G695.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L4 : G4.all (fun x => search 12 (12 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_16 : ((ords5.drop 16).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_1_3_0 : ((ords1.drop 0).take 1).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_2_15_1_key : (ords2.drop 1).take 1 = [[0, 1]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_5_7_74_key : (ords5.drop 74).take 1 = [[2, 0, 3, 1, 4]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_0_1 : tab 0 1 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_3_12 : tab 3 12 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_6_15 : tab 6 15 = 0 := by decide +kernel

end RC
