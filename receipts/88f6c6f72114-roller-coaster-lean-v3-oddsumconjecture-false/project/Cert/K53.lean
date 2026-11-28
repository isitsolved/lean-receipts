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
theorem S_6_4_165 : ((ords6.drop 165).take 13).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1968 : ((ords7.drop 1968).take 22).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2279 : ((ords7.drop 2279).take 7).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L631 : G631.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3221 : ((ords7.drop 3221).take 25).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3480 : ((ords7.drop 3480).take 15).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_507 : ((ords7.drop 507).take 7).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_443 : ((ords6.drop 443).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L535 : G535.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E162 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (11, 136), (3, 0), (7, 0)] 259417 = some (G226 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_8_15 : ((ords4.drop 15).take 1).all (checkEntry 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1229 : ((ords7.drop 1229).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_530 : ((ords6.drop 530).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E205 : expand 17 3 6 [(4, 15), (0, 0), (2, 2), (3, 2), (1, 0), (5, 0)] 559321 = some (G29 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E104 : expand 17 3 6 [(2, 3), (0, 0), (4, 10), (3, 2), (5, 2), (1, 0)] 549081 = some (G684 ++ (G685 ++ (G686 ++ (G687 ++ [])))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_263_key : (ords6.drop 263).take 1 = [[3, 1, 0, 4, 2, 5]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_3_9_5_key : (ords3.drop 5).take 1 = [[0, 1, 2]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_269_val : lookupRaw [3, 1, 0, 2, 4, 5] 6 = some 9714 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_0_12 : tab 0 12 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_5_9 : tab 5 9 = 0 := by decide +kernel

end RC
