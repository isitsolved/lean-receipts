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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7571 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_2_2248 : ((ords7.drop 2248).take 68).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L998 : G998.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L142 : G142.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L985 : G985.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L908 : G908.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3875 : ((ords7.drop 3875).take 9).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L35 : G35.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1994 : ((ords7.drop 1994).take 27).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L768 : G768.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_277 : ((ords6.drop 277).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L451 : G451.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_118 : ((ords5.drop 118).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E79 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (1, 0), (11, 672), (7, 32), (9, 32), (5, 0)] 252377 = some (G730 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E122 : expand 17 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (5, 10), (7, 10), (1, 0), (3, 0)] 399065 = some (G555 ++ (G556 ++ (G557 ++ (G558 ++ (G559 ++ (G560 ++ (G561 ++ (G562 ++ [])))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_172 : ((ords6.drop 172).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem ords_len_7 : ords7.length = 5040 := by decide +kernel

end RC
