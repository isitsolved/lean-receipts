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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7639 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_2_4764 : ((ords7.drop 4764).take 80).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3239 : ((ords7.drop 3239).take 7).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L366 : G366.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_4793 : ((ords7.drop 4793).take 66).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_478 : ((ords6.drop 478).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L400 : G400.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L564 : G564.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L51 : G51.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E186 : expand 17 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (1, 0), (5, 8), (3, 0), (7, 0)] 401113 = some (G127 ++ (G128 ++ (G129 ++ (G130 ++ (G131 ++ (G132 ++ (G133 ++ (G134 ++ (G135 ++ []))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_104 : ((ords5.drop 104).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E125 : expand 17 3 9 [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (5, 10), (1, 0), (7, 8), (3, 0)] 399833 = some (G515 ++ (G516 ++ (G517 ++ (G518 ++ (G519 ++ (G520 ++ (G521 ++ (G522 ++ [])))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_554 : ((ords6.drop 554).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_8_6 : ((ords4.drop 6).take 1).all (checkEntry 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E117 : expand 17 3 6 [(2, 3), (4, 11), (5, 11), (0, 0), (1, 0), (3, 0)] 536793 = some (G583 ++ (G584 ++ (G585 ++ (G586 ++ (G587 ++ (G588 ++ (G589 ++ (G590 ++ ([(9, [(6, 63), (2, 3), (8, 187), (4, 11), (5, 11), (0, 0), (1, 0), (3, 0), (7, 0)], 401369)] ++ ([(9, [(6, 63), (2, 3), (4, 11), (8, 171), (5, 11), (0, 0), (1, 0), (3, 0), (7, 0)], 399577)] ++ (G591 ++ (G592 ++ (G593 ++ (G594 ++ (G595 ++ (G596 ++ (G597 ++ []))))))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L536 : G536.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_54 : ((ords5.drop 54).take 6).all (checkEntry 7) = true := by decide +kernel

end RC
