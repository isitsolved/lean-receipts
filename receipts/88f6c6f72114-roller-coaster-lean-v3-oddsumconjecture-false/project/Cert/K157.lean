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
theorem S_7_4_3122 : ((ords7.drop 3122).take 32).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L954 : G954.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_508 : ((ords6.drop 508).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1697 : ((ords7.drop 1697).take 7).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1800 : ((ords7.drop 1800).take 6).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1004 : G1004.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3610 : ((ords7.drop 3610).take 37).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_78 : ((ords5.drop 78).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_104 : ((ords5.drop 104).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_774 : ((ords7.drop 774).take 6).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_285 : ((ords6.drop 285).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_327 : ((ords6.drop 327).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_138 : ((ords6.drop 138).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_23 : ((ords5.drop 23).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E73 : expand 17 3 9 [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (3, 2), (1, 0), (7, 32), (5, 0)] 399833 = some (G762 ++ (G763 ++ (G764 ++ (G765 ++ [])))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_542_key : (ords6.drop 542).take 1 = [[4, 0, 5, 2, 3, 1]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_4_12 : tab 4 12 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_7_12 : tab 7 12 = 0 := by decide +kernel

end RC
