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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7636 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem L719 : G719.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3268 : ((ords7.drop 3268).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_697 : ((ords7.drop 697).take 25).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3545 : ((ords7.drop 3545).take 23).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1822 : ((ords7.drop 1822).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L122 : G122.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1014 : G1014.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4011 : ((ords7.drop 4011).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_8_23 : ((ords4.drop 23).take 1).all (checkEntry 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_64 : ((ords5.drop 64).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L362 : G362.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_165 : ((ords6.drop 165).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L336 : G336.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_272 : ((ords6.drop 272).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L306 : G306.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L274 : G274.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
