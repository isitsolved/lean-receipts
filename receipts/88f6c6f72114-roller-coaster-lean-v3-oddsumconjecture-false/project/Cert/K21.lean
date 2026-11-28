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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7599 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_6_3_412 : ((ords6.drop 412).take 27).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_4490 : ((ords7.drop 4490).take 17).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1338 : ((ords7.drop 1338).take 30).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_4507 : ((ords7.drop 4507).take 19).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L973 : G973.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_93 : ((ords6.drop 93).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_98 : ((ords5.drop 98).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L637 : G637.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L834 : G834.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L177 : G177.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L532 : G532.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_35 : ((ords5.drop 35).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L419 : G419.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E196 : expand 17 3 6 [(5, 31), (2, 3), (0, 0), (4, 10), (1, 0), (3, 0)] 555225 = some (G68 ++ (G69 ++ (G70 ++ (G71 ++ (G72 ++ []))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_2059 : ((ords7.drop 2059).take 1).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L704 : G704.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
