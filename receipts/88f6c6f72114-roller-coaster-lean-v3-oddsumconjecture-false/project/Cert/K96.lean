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
theorem S_7_2_407 : ((ords7.drop 407).take 69).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_2_476 : ((ords7.drop 476).take 66).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L679 : G679.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4594 : ((ords7.drop 4594).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_944 : ((ords7.drop 944).take 22).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L116 : G116.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L417 : G417.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L290 : G290.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L351 : G351.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L688 : G688.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L120 : G120.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L799 : G799.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E106 : expand 17 3 6 [(5, 31), (2, 3), (0, 0), (3, 2), (4, 2), (1, 0)] 555225 = some (G673 ++ (G674 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L373 : G373.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_95 : ((ords5.drop 95).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_2_10_1_val : lookupRaw [0, 1] 10 = some 13106 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_5_7_40_key : (ords5.drop 40).take 1 = [[4, 3, 1, 0, 2]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem ords_len_3 : ords3.length = 6 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_2_14 : tab 2 14 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_6_11 : tab 6 11 = 0 := by decide +kernel

end RC
