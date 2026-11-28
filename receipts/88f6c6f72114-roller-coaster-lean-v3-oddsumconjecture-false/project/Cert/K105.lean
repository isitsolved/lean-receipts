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
theorem S_7_4_2241 : ((ords7.drop 2241).take 30).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_2_2182 : ((ords7.drop 2182).take 66).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1016 : ((ords7.drop 1016).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2940 : ((ords7.drop 2940).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2110 : ((ords7.drop 2110).take 22).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L782 : G782.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L474 : G474.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_430 : ((ords6.drop 430).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L493 : G493.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_7_5 : ((ords4.drop 5).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_6_0 : ((ords4.drop 0).take 4).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1983 : ((ords7.drop 1983).take 2).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L697 : G697.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L16 : G16.all (fun x => search 12 (12 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_103 : ((ords5.drop 103).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_1_10_0_key : (ords1.drop 0).take 1 = [[0]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_2_15_1_val : lookupRaw [0, 1] 15 = some 667865 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_5_7_74_val : lookupRaw [2, 0, 3, 1, 4] 7 = some 10800 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_0_2 : tab 0 2 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_3_13 : tab 3 13 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_7_0 : tab 7 0 = 0 := by decide +kernel

end RC
