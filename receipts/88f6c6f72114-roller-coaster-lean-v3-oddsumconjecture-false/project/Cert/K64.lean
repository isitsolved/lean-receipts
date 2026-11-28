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
theorem S_7_4_2801 : ((ords7.drop 2801).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2396 : ((ords7.drop 2396).take 19).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_405 : ((ords6.drop 405).take 6).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2434 : ((ords7.drop 2434).take 54).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_4239 : ((ords7.drop 4239).take 18).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1929 : ((ords7.drop 1929).take 30).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2950 : ((ords7.drop 2950).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L271 : G271.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E209 : expand 12 7 3 (mkSt [0, 2, 1]) 12369 = some (G25 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L548 : G548.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L188 : G188.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L275 : G275.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L317 : G317.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_296 : ((ords6.drop 296).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L264 : G264.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_269_key : (ords6.drop 269).take 1 = [[3, 1, 0, 2, 4, 5]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_4_8_20_key : (ords4.drop 20).take 1 = [[3, 0, 1, 2]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_578_val : lookupRaw [0, 4, 5, 2, 1, 3] 6 = some 8945 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_1_13 : tab 1 13 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_5_15 : tab 5 15 = 0 := by decide +kernel

end RC
