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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7485 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_6_6_304 : ((ords6.drop 304).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2085 : ((ords7.drop 2085).take 25).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L589 : G589.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1786 : ((ords7.drop 1786).take 23).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3520 : ((ords7.drop 3520).take 25).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L329 : G329.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_47 : ((ords5.drop 47).take 3).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3799 : ((ords7.drop 3799).take 9).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_3 : ((ords5.drop 3).take 3).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L636 : G636.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E17 : expand 17 3 6 [(4, 15), (2, 3), (0, 0), (3, 2), (5, 2), (1, 0)] 551129 = some (G973 ++ (G974 ++ (G975 ++ []))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E115 : expand 17 3 6 [(5, 31), (2, 3), (4, 11), (0, 0), (1, 0), (3, 0)] 557273 = some (G601 ++ (G602 ++ (G603 ++ (G604 ++ (G605 ++ []))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L237 : G237.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E227 : expand 12 4 6 (mkSt [4, 1, 3, 5, 0, 2]) 9146 = some (G6 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L628 : G628.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_2_1_0 : ((ords2.drop 0).take 2).all (checkEntry 1) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_4_8_2_key : (ords4.drop 2).take 1 = [[2, 1, 3, 0]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_274_val : lookupRaw [4, 1, 3, 0, 5, 2] 6 = some 9208 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_0_14 : tab 0 14 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_5_11 : tab 5 11 = 0 := by decide +kernel

end RC
