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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7494 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_6_3_576 : ((ords6.drop 576).take 26).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E98 : expand 17 4 9 [(2, 3), (6, 59), (4, 11), (0, 0), (8, 170), (3, 2), (7, 34), (1, 0), (5, 0)] 397273 = some (G696 ++ (G697 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_118 : ((ords6.drop 118).take 13).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3434 : ((ords7.drop 3434).take 9).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_6 : ((ords5.drop 6).take 4).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_130 : ((ords7.drop 130).take 18).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_872 : ((ords7.drop 872).take 7).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L829 : G829.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L448 : G448.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_428 : ((ords6.drop 428).take 3).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E83 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (11, 674), (1, 0), (7, 32), (5, 0), (9, 0)] 253241 = some (G726 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L760 : G760.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L305 : G305.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L331 : G331.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_7_20 : ((ords4.drop 20).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L804 : G804.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
