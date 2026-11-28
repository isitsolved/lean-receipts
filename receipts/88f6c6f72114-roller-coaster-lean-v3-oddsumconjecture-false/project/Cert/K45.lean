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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7603 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_4_3255 : ((ords7.drop 3255).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E156 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)] 257625 = some (G276 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_155 : ((ords6.drop 155).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E119 : expand 17 4 9 [(6, 63), (2, 3), (4, 11), (8, 171), (5, 11), (0, 0), (1, 0), (3, 0), (7, 0)] 399577 = some (G578 ++ (G579 ++ (G580 ++ []))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3153 : ((ords7.drop 3153).take 23).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3271 : ((ords7.drop 3271).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_387 : ((ords7.drop 387).take 52).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_108 : ((ords5.drop 108).take 3).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2664 : ((ords7.drop 2664).take 34).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_0 : ((ords6.drop 0).take 134).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L186 : G186.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L84 : G84.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_5_116 : ((ords5.drop 116).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_2_4936 : ((ords7.drop 4936).take 104).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L163 : G163.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L741 : G741.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
