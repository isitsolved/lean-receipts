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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7602 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem L803 : G803.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L570 : G570.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_3_149 : ((ords6.drop 149).take 27).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_451 : ((ords6.drop 451).take 12).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E169 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)] 259705 = some (G217 ++ (G218 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3043 : ((ords7.drop 3043).take 21).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_180 : ((ords6.drop 180).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L41 : G41.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E14 : expand 17 3 6 [(5, 31), (2, 3), (3, 3), (0, 0), (1, 0), (4, 0)] 553177 = some (G980 ++ (G981 ++ (G982 ++ (G983 ++ (G984 ++ []))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L752 : G752.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1039 : G1039.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_7_8 : ((ords4.drop 8).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_4015 : ((ords7.drop 4015).take 1).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1862 : ((ords7.drop 1862).take 1).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L657 : G657.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem ords_eq_6 : allOrds 6 = ords6 := by decide +kernel

end RC
