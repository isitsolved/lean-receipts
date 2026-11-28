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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7616 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem L581 : G581.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3129 : ((ords7.drop 3129).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_536 : ((ords7.drop 536).take 16).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3176 : ((ords7.drop 3176).take 23).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1149 : ((ords7.drop 1149).take 16).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3949 : ((ords7.drop 3949).take 9).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1859 : ((ords7.drop 1859).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_221 : ((ords6.drop 221).take 22).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L442 : G442.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E6 : expand 17 3 6 [(4, 15), (2, 3), (3, 3), (0, 0), (1, 0), (5, 0)] 555225 = some (G1001 ++ (G1002 ++ (G1003 ++ []))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1019 : ((ords7.drop 1019).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_89 : ((ords5.drop 89).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1981 : ((ords7.drop 1981).take 2).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L714 : G714.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E42 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (3, 2), (11, 546), (1, 0), (5, 0), (9, 0)] 252921 = some (G850 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L413 : G413.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
