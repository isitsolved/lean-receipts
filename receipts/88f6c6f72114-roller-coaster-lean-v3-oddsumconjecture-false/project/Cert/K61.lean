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
theorem S_7_2_3954 : ((ords7.drop 3954).take 71).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2294 : ((ords7.drop 2294).take 22).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_53 : ((ords5.drop 53).take 3).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2234 : ((ords7.drop 2234).take 19).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3837 : ((ords7.drop 3837).take 19).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_268 : ((ords6.drop 268).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_425 : ((ords6.drop 425).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_7_16 : ((ords4.drop 16).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_396 : ((ords6.drop 396).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L150 : G150.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L538 : G538.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1016 : G1016.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L312 : G312.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_69 : ((ords5.drop 69).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E25 : expand 17 3 9 [(6, 63), (2, 3), (4, 11), (8, 171), (7, 43), (0, 0), (3, 2), (1, 0), (5, 0)] 398041 = some (G918 ++ (G919 ++ (G920 ++ (G921 ++ (G922 ++ (G923 ++ (G924 ++ (G925 ++ (G926 ++ (G927 ++ (G928 ++ []))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_141_key : (ords6.drop 141).take 1 = [[3, 1, 2, 5, 4, 0]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_4_8_3_val : lookupRaw [2, 1, 0, 3] 8 = some 11739 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_542_val : lookupRaw [4, 0, 5, 2, 3, 1] 6 = some 8972 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_1_12 : tab 1 12 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_5_14 : tab 5 14 = 0 := by decide +kernel

end RC
