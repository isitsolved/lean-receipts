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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7623 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_5_7_28 : ((ords5.drop 28).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_2_4459 : ((ords7.drop 4459).take 66).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L125 : G125.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1165 : ((ords7.drop 1165).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L302 : G302.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1779 : ((ords7.drop 1779).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_571 : ((ords6.drop 571).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1183 : ((ords7.drop 1183).take 6).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_138 : ((ords6.drop 138).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L158 : G158.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L347 : G347.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_7_15 : ((ords4.drop 15).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L455 : G455.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L533 : G533.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_1_4800 : ((ords7.drop 4800).take 240).all (checkEntry 1) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L61 : G61.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
