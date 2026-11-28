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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7631 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem L118 : G118.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1516 : ((ords7.drop 1516).take 23).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L907 : G907.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3154 : ((ords7.drop 3154).take 7).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2809 : ((ords7.drop 2809).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_5_83 : ((ords5.drop 83).take 7).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_320 : ((ords6.drop 320).take 11).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L500 : G500.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L737 : G737.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_2_9_1 : ((ords2.drop 1).take 1).all (checkEntry 9) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E109 : expand 17 3 6 [(2, 3), (5, 27), (0, 0), (3, 2), (1, 0), (4, 0)] 549081 = some (G667 ++ (G668 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_7_14 : ((ords4.drop 14).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L295 : G295.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E54 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (7, 34), (1, 0), (9, 32), (5, 0)] 250201 = some (G800 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E33 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (11, 546), (1, 0), (9, 32), (5, 0)] 251929 = some (G882 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_164 : ((ords6.drop 164).take 1).all (checkEntry 6) = true := by decide +kernel

end RC
