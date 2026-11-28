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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7592 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_4_3647 : ((ords7.drop 3647).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1038 : ((ords7.drop 1038).take 26).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L930 : G930.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L654 : G654.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L541 : G541.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_535 : ((ords7.drop 535).take 11).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3557 : ((ords7.drop 3557).take 43).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3903 : ((ords7.drop 3903).take 9).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L593 : G593.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E167 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (3, 0), (11, 128), (7, 0)] 257657 = some (G221 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E200 : expand 17 3 6 [(2, 3), (0, 0), (4, 10), (1, 0), (5, 8), (3, 0)] 540889 = some (G40 ++ (G41 ++ (G42 ++ (G43 ++ (G44 ++ (G45 ++ (G46 ++ (G47 ++ (G48 ++ (G49 ++ (G50 ++ []))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L270 : G270.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L14 : G14.all (fun x => search 12 (12 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E8 : expand 17 3 6 [(2, 3), (4, 11), (3, 3), (0, 0), (5, 2), (1, 0)] 549081 = some (G998 ++ (G999 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1018 : G1018.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E152 : expand 17 2 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (11, 136), (3, 0), (7, 0)] 259385 = some (G282 ++ (G283 ++ [])) := by decide +kernel

end RC
