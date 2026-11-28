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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7637 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_6_3_23 : ((ords6.drop 23).take 26).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3720 : ((ords7.drop 3720).take 20).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1010 : ((ords7.drop 1010).take 28).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_4097 : ((ords7.drop 4097).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L40 : G40.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2978 : ((ords7.drop 2978).take 9).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L121 : G121.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2227 : ((ords7.drop 2227).take 7).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L919 : G919.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E210 : expand 12 6 3 (mkSt [0, 1, 2]) 12763 = some (G24 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1017 : G1017.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E101 : expand 17 4 9 [(2, 3), (6, 59), (4, 11), (0, 0), (8, 170), (3, 2), (1, 0), (7, 32), (5, 0)] 397273 = some (G691 ++ (G692 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_8_17 : ((ords4.drop 17).take 1).all (checkEntry 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_3_7_2 : ((ords3.drop 2).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E198 : expand 17 3 6 [(2, 3), (0, 0), (5, 26), (4, 10), (1, 0), (3, 0)] 549081 = some (G62 ++ (G63 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E102 : expand 17 3 6 [(5, 31), (2, 3), (0, 0), (4, 10), (3, 2), (1, 0)] 559321 = some (G689 ++ (G690 ++ [])) := by decide +kernel

end RC
