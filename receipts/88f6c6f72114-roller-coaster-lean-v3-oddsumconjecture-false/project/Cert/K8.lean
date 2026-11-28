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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7631 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem L681 : G681.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3199 : ((ords7.drop 3199).take 22).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_654 : ((ords7.drop 654).take 21).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3246 : ((ords7.drop 3246).take 22).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1236 : ((ords7.drop 1236).take 16).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L91 : G91.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L663 : G663.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_556 : ((ords6.drop 556).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_8_0 : ((ords4.drop 0).take 1).all (checkEntry 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_15 : ((ords5.drop 15).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L157 : G157.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_447 : ((ords6.drop 447).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L318 : G318.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_63 : ((ords5.drop 63).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_8_22 : ((ords4.drop 22).take 1).all (checkEntry 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L67 : G67.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
