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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7550 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_2_977 : ((ords7.drop 977).take 71).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2215 : ((ords7.drop 2215).take 19).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L696 : G696.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2013 : ((ords7.drop 2013).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3648 : ((ords7.drop 3648).take 21).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L623 : G623.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_11 : ((ords6.drop 11).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_2038 : ((ords7.drop 2038).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1820 : ((ords7.drop 1820).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L710 : G710.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_87 : ((ords5.drop 87).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E199 : expand 17 3 6 [(2, 3), (0, 0), (4, 10), (5, 10), (1, 0), (3, 0)] 538841 = some (G51 ++ (G52 ++ (G53 ++ (G54 ++ (G55 ++ (G56 ++ (G57 ++ (G58 ++ (G59 ++ (G60 ++ (G61 ++ []))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_150 : ((ords6.drop 150).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L781 : G781.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L184 : G184.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L568 : G568.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
