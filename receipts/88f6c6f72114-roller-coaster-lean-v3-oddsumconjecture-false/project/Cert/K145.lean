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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7596 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_2_148 : ((ords7.drop 148).take 83).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L658 : G658.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_2_2960 : ((ords7.drop 2960).take 72).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L885 : G885.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E184 : expand 17 4 9 [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (1, 0), (5, 8), (7, 8), (3, 0)] 397785 = some (G138 ++ (G139 ++ (G140 ++ []))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_293 : ((ords6.drop 293).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E150 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (3, 0), (11, 128), (7, 0)] 257561 = some (G285 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3217 : ((ords7.drop 3217).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L434 : G434.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L203 : G203.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L838 : G838.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E57 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0), (9, 0)] 253081 = some (G796 ++ (G797 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_85 : ((ords6.drop 85).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L228 : G228.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_431 : ((ords6.drop 431).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L671 : G671.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
