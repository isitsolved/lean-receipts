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
theorem L579 : G579.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2997 : ((ords7.drop 2997).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_415 : ((ords7.drop 415).take 22).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3107 : ((ords7.drop 3107).take 22).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_917 : ((ords7.drop 917).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3791 : ((ords7.drop 3791).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1130 : ((ords7.drop 1130).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_160 : ((ords6.drop 160).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3392 : ((ords7.drop 3392).take 7).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_2069 : ((ords7.drop 2069).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L836 : G836.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L547 : G547.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_543 : ((ords6.drop 543).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E105 : expand 17 3 6 [(2, 3), (0, 0), (4, 10), (3, 2), (1, 0), (5, 0)] 551129 = some (G675 ++ (G676 ++ (G677 ++ (G678 ++ (G679 ++ (G680 ++ (G681 ++ (G682 ++ (G683 ++ []))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E88 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (1, 0), (7, 32), (9, 32), (5, 0)] 250361 = some (G711 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L412 : G412.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
