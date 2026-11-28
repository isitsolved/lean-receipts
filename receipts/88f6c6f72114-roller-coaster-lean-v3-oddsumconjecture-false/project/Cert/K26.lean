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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7584 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_6_4_42 : ((ords6.drop 42).take 11).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1027 : G1027.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_373 : ((ords6.drop 373).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4106 : ((ords7.drop 4106).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2063 : ((ords7.drop 2063).take 7).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_769 : ((ords7.drop 769).take 20).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L132 : G132.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_628 : ((ords6.drop 628).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3055 : ((ords7.drop 3055).take 5).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L525 : G525.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L922 : G922.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E69 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (11, 674), (7, 34), (1, 0), (5, 0), (9, 0)] 253273 = some (G769 ++ (G770 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L864 : G864.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E219 : expand 12 5 5 (mkSt [2, 0, 1, 3, 4]) 11020 = some (G15 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L833 : G833.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L812 : G812.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
