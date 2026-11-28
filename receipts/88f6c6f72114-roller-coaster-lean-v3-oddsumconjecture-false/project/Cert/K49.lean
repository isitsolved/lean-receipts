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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7605 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem L630 : G630.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1853 : ((ords7.drop 1853).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_7_21 : ((ords4.drop 21).take 3).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3285 : ((ords7.drop 3285).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3175 : ((ords7.drop 3175).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_308 : ((ords6.drop 308).take 6).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_74 : ((ords6.drop 74).take 6).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L700 : G700.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_253 : ((ords6.drop 253).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E15 : expand 17 3 6 [(2, 3), (5, 27), (3, 3), (0, 0), (1, 0), (4, 0)] 547033 = some (G977 ++ (G978 ++ (G979 ++ []))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L984 : G984.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L187 : G187.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L96 : G96.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E43 : expand 17 3 9 [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0)] 399833 = some (G846 ++ (G847 ++ (G848 ++ (G849 ++ [])))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L594 : G594.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L934 : G934.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
