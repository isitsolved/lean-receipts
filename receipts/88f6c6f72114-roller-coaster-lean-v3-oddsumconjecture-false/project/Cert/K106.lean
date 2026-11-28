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
theorem S_7_4_4031 : ((ords7.drop 4031).take 9).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_2_2754 : ((ords7.drop 2754).take 66).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L180 : G180.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L685 : G685.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_2026 : ((ords7.drop 2026).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L911 : G911.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L675 : G675.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_609 : ((ords6.drop 609).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E100 : expand 17 4 9 [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (3, 2), (1, 0), (7, 32), (5, 0)] 397273 = some (G693 ++ (G694 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L342 : G342.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_434 : ((ords6.drop 434).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E166 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (11, 136), (3, 0), (7, 0)] 257433 = some (G222 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_423 : ((ords6.drop 423).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1978 : ((ords7.drop 1978).take 1).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L167 : G167.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_1_10_0_val : lookupRaw [0] 10 = some 5787 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_3_9_0_key : (ords3.drop 0).take 1 = [[2, 1, 0]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_5_7_79_key : (ords5.drop 79).take 1 = [[2, 0, 1, 3, 4]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_0_3 : tab 0 3 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_3_14 : tab 3 14 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_7_6 : tab 7 6 = 0 := by decide +kernel

end RC
