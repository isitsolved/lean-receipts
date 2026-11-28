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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7598 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_4_2793 : ((ords7.drop 2793).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L182 : G182.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_463 : ((ords6.drop 463).take 9).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L513 : G513.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2973 : ((ords7.drop 2973).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1714 : ((ords7.drop 1714).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_382 : ((ords6.drop 382).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_5_0 : ((ords4.drop 0).take 7).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_498 : ((ords6.drop 498).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_473 : ((ords6.drop 473).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E223 : expand 12 4 6 (mkSt [3, 1, 4, 5, 0, 2]) 9149 = some (G11 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L43 : G43.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E107 : expand 17 3 6 [(2, 3), (5, 27), (0, 0), (3, 2), (4, 2), (1, 0)] 549081 = some (G672 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_303 : ((ords6.drop 303).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L44 : G44.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L414 : G414.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
