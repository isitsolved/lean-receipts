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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7568 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_2_3551 : ((ords7.drop 3551).take 68).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1001 : G1001.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L159 : G159.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L996 : G996.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L909 : G909.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_0 : ((ords7.drop 0).take 970).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L47 : G47.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2379 : ((ords7.drop 2379).take 41).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L787 : G787.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_536 : ((ords6.drop 536).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L732 : G732.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L399 : G399.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E46 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (7, 34), (9, 34), (1, 0), (5, 0)] 252249 = some (G811 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L617 : G617.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_547 : ((ords6.drop 547).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L827 : G827.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
