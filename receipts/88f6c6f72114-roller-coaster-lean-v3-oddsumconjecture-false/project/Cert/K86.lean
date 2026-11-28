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
theorem S_7_4_1297 : ((ords7.drop 1297).take 24).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_947 : ((ords7.drop 947).take 22).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L916 : G916.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L591 : G591.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4178 : ((ords7.drop 4178).take 59).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1014 : ((ords7.drop 1014).take 9).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E3 : expand 12 8 2 (mkSt [0, 1]) 13106 = some (G1049 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_308 : ((ords6.drop 308).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3674 : ((ords7.drop 3674).take 15).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_258 : ((ords6.drop 258).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1976 : ((ords7.drop 1976).take 2).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L712 : G712.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L963 : G963.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1219 : ((ords7.drop 1219).take 1).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L338 : G338.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L577 : G577.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
