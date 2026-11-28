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
theorem S_7_2_1593 : ((ords7.drop 1593).take 69).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_2_845 : ((ords7.drop 845).take 66).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_4_55 : ((ords5.drop 55).take 17).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1856 : ((ords7.drop 1856).take 2).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3198 : ((ords7.drop 3198).take 6).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L134 : G134.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L740 : G740.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L350 : G350.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3075 : ((ords7.drop 3075).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_281 : ((ords6.drop 281).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_321 : ((ords6.drop 321).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L810 : G810.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L3 : G3.all (fun x => search 12 (12 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L239 : G239.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_154 : ((ords6.drop 154).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_274_key : (ords6.drop 274).take 1 = [[4, 1, 3, 0, 5, 2]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_5_7_45_key : (ords5.drop 45).take 1 = [[4, 1, 3, 0, 2]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem ords_eq_0 : allOrds 0 = [[]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_3_10 : tab 3 10 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_6_13 : tab 6 13 = 0 := by decide +kernel

end RC
