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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7518 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_2_2820 : ((ords7.drop 2820).take 70).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_675 : ((ords7.drop 675).take 22).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L814 : G814.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L36 : G36.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_552 : ((ords7.drop 552).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_303 : ((ords6.drop 303).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L424 : G424.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L266 : G266.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1051 : G1051.all (fun x => search 12 (12 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L559 : G559.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_306 : ((ords6.drop 306).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L445 : G445.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E38 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (11, 554), (3, 2), (1, 0), (5, 0), (9, 0)] 254809 = some (G856 ++ (G857 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E110 : expand 17 3 6 [(2, 3), (0, 0), (5, 26), (3, 2), (1, 0), (4, 0)] 549081 = some (G666 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L449 : G449.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L786 : G786.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
