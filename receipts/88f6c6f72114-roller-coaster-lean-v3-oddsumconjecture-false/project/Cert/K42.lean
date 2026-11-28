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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7587 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_4_1760 : ((ords7.drop 1760).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3547 : ((ords7.drop 3547).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L467 : G467.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1746 : ((ords7.drop 1746).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2286 : ((ords7.drop 2286).take 44).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L435 : G435.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L898 : G898.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L334 : G334.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L308 : G308.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L597 : G597.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_106 : ((ords5.drop 106).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_555 : ((ords6.drop 555).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L868 : G868.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E216 : expand 12 5 5 (mkSt [4, 3, 1, 0, 2]) 11020 = some (G18 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E232 : expand 12 4 6 (mkSt [0, 4, 5, 2, 1, 3]) 8945 = some (G1 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_1_600 : ((ords6.drop 600).take 120).all (checkEntry 1) = true := by decide +kernel

end RC
