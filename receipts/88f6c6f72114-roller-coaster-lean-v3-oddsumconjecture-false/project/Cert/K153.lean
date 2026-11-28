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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7533 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_4_147 : ((ords7.drop 147).take 29).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L764 : G764.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L526 : G526.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_108 : ((ords6.drop 108).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_134 : ((ords6.drop 134).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L592 : G592.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_250 : ((ords6.drop 250).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L241 : G241.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1086 : ((ords7.drop 1086).take 36).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_319 : ((ords6.drop 319).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E212 : expand 12 5 4 (mkSt [2, 1, 0, 3]) 11739 = some (G22 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E183 : expand 17 3 9 [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (1, 0), (5, 8), (7, 8), (3, 0)] 397785 = some (G141 ++ (G142 ++ (G143 ++ (G144 ++ (G145 ++ (G146 ++ [])))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E1 : expand 12 6 1 (mkSt [0]) 13106 = some (G1051 ++ (G1052 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L486 : G486.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E35 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (11, 546), (1, 0), (5, 0), (9, 0)] 254809 = some (G879 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1050 : G1050.all (fun x => search 12 (12 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
