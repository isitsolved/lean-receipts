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
theorem S_5_4_101 : ((ords5.drop 101).take 14).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_3_9_2 : ((ords3.drop 2).take 1).all (checkEntry 9) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L415 : G415.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_531 : ((ords6.drop 531).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_438 : ((ords6.drop 438).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4040 : ((ords7.drop 4040).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L418 : G418.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2042 : ((ords7.drop 2042).take 21).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_698 : ((ords7.drop 698).take 16).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E65 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (11, 674), (7, 34), (1, 0), (9, 32), (5, 0)] 252377 = some (G776 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E114 : expand 17 3 6 [(4, 15), (2, 3), (0, 0), (1, 0), (3, 0), (5, 0)] 557273 = some (G606 ++ (G607 ++ (G608 ++ (G609 ++ (G610 ++ (G611 ++ (G612 ++ []))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L705 : G705.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L316 : G316.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_14 : ((ords5.drop 14).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_581 : ((ords6.drop 581).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E142 : expand 17 2 12 [(10, 1023), (6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)] 259865 = some (G350 ++ []) := by decide +kernel

end RC
