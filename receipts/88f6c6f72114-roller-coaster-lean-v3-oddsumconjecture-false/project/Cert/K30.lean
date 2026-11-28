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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7616 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_1_0 : ((ords7.drop 0).take 600).all (checkEntry 1) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_153 : ((ords6.drop 153).take 12).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E224 : expand 12 4 6 (mkSt [3, 1, 0, 4, 5, 2]) 9235 = some (G9 ++ (G10 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L720 : G720.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2714 : ((ords7.drop 2714).take 43).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1470 : ((ords7.drop 1470).take 22).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L297 : G297.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_780 : ((ords7.drop 780).take 4).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E113 : expand 17 3 6 [(4, 15), (2, 3), (0, 0), (1, 0), (5, 8), (3, 0)] 542937 = some (G613 ++ (G614 ++ (G615 ++ (G616 ++ (G617 ++ (G618 ++ (G619 ++ (G620 ++ (G621 ++ (G622 ++ (G623 ++ (G624 ++ (G625 ++ (G626 ++ (G627 ++ (G628 ++ (G629 ++ (G630 ++ (G631 ++ (G632 ++ (G633 ++ []))))))))))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L371 : G371.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_286 : ((ords6.drop 286).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3050 : ((ords7.drop 3050).take 5).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L440 : G440.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1023 : G1023.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E39 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (3, 2), (11, 546), (1, 0), (5, 0), (9, 0)] 254905 = some (G854 ++ (G855 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L857 : G857.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
