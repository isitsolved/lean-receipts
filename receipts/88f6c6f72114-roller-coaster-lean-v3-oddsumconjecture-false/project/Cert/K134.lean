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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7625 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem L805 : G805.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L574 : G574.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_3_284 : ((ords6.drop 284).take 27).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_498 : ((ords6.drop 498).take 12).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L375 : G375.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3086 : ((ords7.drop 3086).take 21).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_284 : ((ords6.drop 284).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L819 : G819.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1019 : G1019.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1029 : G1029.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L52 : G52.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L460 : G460.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E76 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (1, 0), (7, 32), (9, 32), (5, 0)] 252249 = some (G733 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E92 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (1, 0), (7, 32), (5, 0), (9, 0)] 251257 = some (G707 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_2042 : ((ords7.drop 2042).take 16).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E40 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (3, 2), (1, 0), (11, 544), (5, 0), (9, 0)] 254937 = some (G853 ++ []) := by decide +kernel

end RC
