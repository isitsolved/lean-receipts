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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7614 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_1_600 : ((ords7.drop 600).take 600).all (checkEntry 1) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_2_306 : ((ords7.drop 306).take 101).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L384 : G384.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_3_0 : ((ords6.drop 0).take 23).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3225 : ((ords7.drop 3225).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2198 : ((ords7.drop 2198).take 17).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E139 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (7, 8), (3, 0), (11, 0)] 263513 = some (G412 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4256 : ((ords7.drop 4256).take 4).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L966 : G966.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1024 : G1024.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_433 : ((ords6.drop 433).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1023 : ((ords7.drop 1023).take 1).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E90 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (11, 674), (1, 0), (7, 32), (5, 0), (9, 0)] 253337 = some (G709 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_167 : ((ords6.drop 167).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L761 : G761.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L224 : G224.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
