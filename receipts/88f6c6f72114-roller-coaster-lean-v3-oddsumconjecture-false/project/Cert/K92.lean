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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7597 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_5_4_13 : ((ords5.drop 13).take 13).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1046 : G1046.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L340 : G340.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1028 : G1028.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_185 : ((ords6.drop 185).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3473 : ((ords7.drop 3473).take 7).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L390 : G390.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_599 : ((ords6.drop 599).take 6).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_542 : ((ords6.drop 542).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E130 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (7, 8), (11, 8), (3, 0)] 261145 = some (G450 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L353 : G353.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L403 : G403.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L19 : G19.all (fun x => search 12 (12 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1008 : ((ords7.drop 1008).take 1).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L809 : G809.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1009 : G1009.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
