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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7637 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_1_3600 : ((ords7.drop 3600).take 600).all (checkEntry 1) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_2_4231 : ((ords7.drop 4231).take 73).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2488 : ((ords7.drop 2488).take 59).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_3_389 : ((ords6.drop 389).take 23).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L964 : G964.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1504 : ((ords7.drop 1504).take 37).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L773 : G773.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2971 : ((ords7.drop 2971).take 7).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L505 : G505.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_8_12 : ((ords4.drop 12).take 1).all (checkEntry 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L345 : G345.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E12 : expand 17 3 6 [(5, 31), (2, 3), (3, 3), (0, 0), (4, 2), (1, 0)] 553177 = some (G987 ++ (G988 ++ (G989 ++ []))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_8_10 : ((ords4.drop 10).take 1).all (checkEntry 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E179 : expand 17 3 9 [(2, 3), (6, 59), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (3, 0), (7, 0)] 398809 = some (G174 ++ (G175 ++ (G176 ++ (G177 ++ (G178 ++ (G179 ++ (G180 ++ (G181 ++ (G182 ++ []))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L87 : G87.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L944 : G944.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
