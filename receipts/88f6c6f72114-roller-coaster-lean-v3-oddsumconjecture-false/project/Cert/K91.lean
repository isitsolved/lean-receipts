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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7519 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_5_1813 : ((ords7.drop 1813).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1201 : ((ords7.drop 1201).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_3_0 : ((ords5.drop 0).take 30).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L664 : G664.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_414 : ((ords6.drop 414).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1975 : ((ords7.drop 1975).take 7).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1192 : ((ords7.drop 1192).take 26).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L698 : G698.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L202 : G202.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_3_8_2 : ((ords3.drop 2).take 1).all (checkEntry 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L406 : G406.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E55 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (7, 34), (1, 0), (9, 32), (5, 0)] 250201 = some (G799 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E229 : expand 12 4 6 (mkSt [4, 1, 3, 0, 2, 5]) 9456 = some (G4 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_84 : ((ords5.drop 84).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L861 : G861.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L959 : G959.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
