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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7490 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem L48 : G48.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L31 : G31.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L281 : G281.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1287 : ((ords7.drop 1287).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_590 : ((ords7.drop 590).take 41).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E145 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (11, 136), (3, 0), (7, 0)] 259321 = some (G292 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_5_0 : ((ords5.drop 0).take 6).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E135 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (7, 8), (3, 0), (11, 0)] 261433 = some (G444 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_548 : ((ords6.drop 548).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L600 : G600.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_568 : ((ords6.drop 568).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E218 : expand 12 5 5 (mkSt [2, 0, 3, 1, 4]) 10800 = some (G16 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_8_9 : ((ords4.drop 9).take 1).all (checkEntry 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L208 : G208.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L456 : G456.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_7_5_1218_key : (ords7.drop 1218).take 1 = [[6, 5, 1, 3, 2, 0, 4]] := by decide +kernel

end RC
