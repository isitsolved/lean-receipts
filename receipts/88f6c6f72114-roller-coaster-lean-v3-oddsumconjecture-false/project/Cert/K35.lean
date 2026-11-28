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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7629 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_1_3000 : ((ords7.drop 3000).take 600).all (checkEntry 1) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_2_3409 : ((ords7.drop 3409).take 73).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_333 : ((ords6.drop 333).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_3_362 : ((ords6.drop 362).take 27).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L830 : G830.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_185 : ((ords7.drop 185).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L744 : G744.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2271 : ((ords7.drop 2271).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L502 : G502.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_8_11 : ((ords4.drop 11).take 1).all (checkEntry 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1808 : ((ords7.drop 1808).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L527 : G527.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L97 : G97.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L299 : G299.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E203 : expand 17 3 6 [(2, 3), (5, 27), (0, 0), (1, 0), (4, 8), (3, 0)] 549081 = some (G31 ++ (G32 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E233 : expand 12 3 7 (mkSt [6, 5, 1, 3, 2, 0, 4]) 8253 = some (G0 ++ []) := by decide +kernel

end RC
