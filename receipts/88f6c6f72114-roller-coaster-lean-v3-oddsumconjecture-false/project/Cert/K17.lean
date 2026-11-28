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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7634 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_6_3_75 : ((ords6.drop 75).take 20).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3856 : ((ords7.drop 3856).take 23).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1182 : ((ords7.drop 1182).take 19).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_4278 : ((ords7.drop 4278).take 23).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L117 : G117.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4260 : ((ords7.drop 4260).take 7).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L245 : G245.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E0 : expand 11 7 1 (mkSt [0]) 5787 = some (G1053 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L380 : G380.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L55 : G55.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L817 : G817.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_7 : ((ords5.drop 7).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L738 : G738.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L550 : G550.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E190 : expand 17 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (7, 42), (1, 0), (3, 0), (5, 0)] 400089 = some (G82 ++ (G83 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L273 : G273.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
