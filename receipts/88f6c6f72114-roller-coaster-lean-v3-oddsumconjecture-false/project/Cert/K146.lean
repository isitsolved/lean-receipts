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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7607 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_2_231 : ((ords7.drop 231).take 75).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L659 : G659.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_0 : ((ords7.drop 0).take 147).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_485 : ((ords6.drop 485).take 13).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E163 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (3, 0), (11, 128), (7, 0)] 259641 = some (G225 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_426 : ((ords6.drop 426).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_41 : ((ords6.drop 41).take 11).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L166 : G166.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_31 : ((ords6.drop 31).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L355 : G355.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L969 : G969.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E51 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (7, 34), (1, 0), (9, 32), (5, 0)] 252185 = some (G805 ++ (G806 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1 : G1.all (fun x => search 12 (12 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L889 : G889.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1011 : G1011.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_5_22 : ((ords4.drop 22).take 2).all (checkEntry 5) = true := by decide +kernel

end RC
