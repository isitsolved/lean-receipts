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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7522 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_2_1662 : ((ords7.drop 1662).take 78).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_552 : ((ords7.drop 552).take 38).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L702 : G702.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L24 : G24.all (fun x => search 12 (12 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_4649 : ((ords7.drop 4649).take 48).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_4_26 : ((ords5.drop 26).take 16).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3997 : ((ords7.drop 3997).take 7).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_513 : ((ords6.drop 513).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_314 : ((ords6.drop 314).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E149 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (11, 136), (3, 0), (7, 0)] 257337 = some (G286 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L891 : G891.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L428 : G428.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L639 : G639.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E71 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (11, 674), (7, 34), (1, 0), (5, 0), (9, 0)] 251289 = some (G767 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L842 : G842.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L10 : G10.all (fun x => search 12 (12 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
