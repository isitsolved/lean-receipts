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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7486 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_5_6_99 : ((ords5.drop 99).take 3).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3463 : ((ords7.drop 3463).take 34).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_746 : ((ords7.drop 746).take 23).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3879 : ((ords7.drop 3879).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3209 : ((ords7.drop 3209).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L614 : G614.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_289 : ((ords6.drop 289).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E118 : expand 17 4 9 [(6, 63), (2, 3), (8, 187), (4, 11), (5, 11), (0, 0), (1, 0), (3, 0), (7, 0)] 401369 = some (G581 ++ (G582 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3713 : ((ords7.drop 3713).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L265 : G265.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L389 : G389.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_287 : ((ords6.drop 287).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_188 : ((ords6.drop 188).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_49 : ((ords5.drop 49).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_136 : ((ords6.drop 136).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_578_key : (ords6.drop 578).take 1 = [[0, 4, 5, 2, 1, 3]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_4_13 : tab 4 13 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_7_13 : tab 7 13 = 0 := by decide +kernel

end RC
