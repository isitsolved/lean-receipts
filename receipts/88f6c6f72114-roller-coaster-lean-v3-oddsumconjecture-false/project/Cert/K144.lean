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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7607 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_6_4_619 : ((ords6.drop 619).take 12).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L606 : G606.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_2_2316 : ((ords7.drop 2316).take 88).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L795 : G795.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L111 : G111.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_243 : ((ords6.drop 243).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E151 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (3, 0), (7, 0), (11, 0)] 261625 = some (G284 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3068 : ((ords7.drop 3068).take 7).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L267 : G267.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1865 : ((ords7.drop 1865).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_3_7_4 : ((ords3.drop 4).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E5 : expand 17 3 6 [(4, 15), (2, 3), (3, 3), (0, 0), (5, 2), (1, 0)] 553177 = some (G1004 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L867 : G867.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L621 : G621.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E7 : expand 17 3 6 [(2, 3), (4, 11), (3, 3), (5, 3), (0, 0), (1, 0)] 549081 = some (G1000 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_3_4_0 : ((ords3.drop 0).take 6).all (checkEntry 4) = true := by decide +kernel

end RC
