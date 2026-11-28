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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7577 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem L699 : G699.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L64 : G64.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E129 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (7, 8), (3, 0), (11, 0)] 263353 = some (G451 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L46 : G46.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_439 : ((ords6.drop 439).take 12).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L609 : G609.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1921 : ((ords7.drop 1921).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L557 : G557.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L234 : G234.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E176 : expand 17 4 9 [(2, 3), (6, 59), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (7, 8), (3, 0)] 397273 = some (G207 ++ (G208 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L793 : G793.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E124 : expand 17 3 9 [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (7, 10), (1, 0), (3, 0)] 397273 = some (G523 ++ (G524 ++ (G525 ++ (G526 ++ (G527 ++ (G528 ++ (G529 ++ (G530 ++ (G531 ++ (G532 ++ (G533 ++ (G534 ++ (G535 ++ (G536 ++ [])))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L897 : G897.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E67 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (11, 674), (7, 34), (1, 0), (9, 32), (5, 0)] 250393 = some (G773 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L310 : G310.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L25 : G25.all (fun x => search 12 (12 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
