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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7518 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_4_2070 : ((ords7.drop 2070).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_989 : ((ords7.drop 989).take 21).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L927 : G927.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L613 : G613.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4488 : ((ords7.drop 4488).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3721 : ((ords7.drop 3721).take 23).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E2 : expand 12 8 2 (mkSt [1, 0]) 13106 = some (G1050 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2623 : ((ords7.drop 2623).take 41).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4274 : ((ords7.drop 4274).take 5).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1026 : ((ords7.drop 1026).take 150).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L758 : G758.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E123 : expand 17 3 9 [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (7, 10), (1, 0), (3, 0)] 397273 = some (G537 ++ (G538 ++ (G539 ++ (G540 ++ (G541 ++ (G542 ++ (G543 ++ (G544 ++ (G545 ++ (G546 ++ (G547 ++ (G548 ++ (G549 ++ (G550 ++ (G551 ++ (G552 ++ (G553 ++ (G554 ++ [])))))))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E9 : expand 17 3 6 [(2, 3), (4, 11), (3, 3), (0, 0), (1, 0), (5, 0)] 551129 = some (G993 ++ (G994 ++ (G995 ++ (G996 ++ (G997 ++ []))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L865 : G865.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L287 : G287.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L32 : G32.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
