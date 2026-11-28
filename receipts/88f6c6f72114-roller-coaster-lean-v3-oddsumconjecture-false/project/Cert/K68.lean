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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7624 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem L477 : G477.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_2_3888 : ((ords7.drop 3888).take 66).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L77 : G77.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_371 : ((ords6.drop 371).take 11).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L139 : G139.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1541 : ((ords7.drop 1541).take 156).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_109 : ((ords6.drop 109).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L553 : G553.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L950 : G950.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_3_6_3 : ((ords3.drop 3).take 3).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_97 : ((ords5.drop 97).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E189 : expand 17 3 6 [(2, 3), (4, 11), (0, 0), (1, 0), (3, 0), (5, 0)] 553177 = some (G84 ++ (G85 ++ (G86 ++ (G87 ++ ([(9, [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (7, 42), (1, 0), (3, 0), (5, 0)], 400089)] ++ ([(9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (1, 0), (3, 0), (5, 0)], 398297)] ++ ([(9, [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (1, 0), (3, 0), (5, 0)], 398297)] ++ (G88 ++ ([(9, [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (1, 0), (7, 40), (3, 0), (5, 0)], 400089)] ++ ([(9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (1, 0), (7, 40), (3, 0), (5, 0)], 398297)] ++ ([(9, [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (1, 0), (7, 40), (3, 0), (5, 0)], 398297)] ++ (G89 ++ (G90 ++ (G91 ++ (G92 ++ (G93 ++ (G94 ++ (G95 ++ [])))))))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L369 : G369.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L233 : G233.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E97 : expand 17 3 9 [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0)] 397273 = some (G698 ++ (G699 ++ (G700 ++ (G701 ++ [])))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L790 : G790.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
