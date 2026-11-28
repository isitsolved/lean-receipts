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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7634 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem L801 : G801.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L566 : G566.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_3_122 : ((ords6.drop 122).take 27).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_35 : ((ords5.drop 35).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E170 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (3, 0), (7, 0), (11, 0)] 263769 = some (G216 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3021 : ((ords7.drop 3021).take 22).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_164 : ((ords6.drop 164).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1829 : ((ords7.drop 1829).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4860 : ((ords7.drop 4860).take 28).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L92 : G92.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L508 : G508.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1040 : G1040.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L745 : G745.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E187 : expand 17 3 9 [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (1, 0), (5, 8), (3, 0), (7, 0)] 399321 = some (G108 ++ (G109 ++ (G110 ++ (G111 ++ (G112 ++ (G113 ++ (G114 ++ (G115 ++ (G116 ++ (G117 ++ (G118 ++ (G119 ++ (G120 ++ (G121 ++ (G122 ++ (G123 ++ (G124 ++ (G125 ++ (G126 ++ []))))))))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L823 : G823.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L522 : G522.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
