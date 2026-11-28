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
theorem S_7_2_608 : ((ords7.drop 608).take 79).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2132 : ((ords7.drop 2132).take 23).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L693 : G693.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1832 : ((ords7.drop 1832).take 21).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3568 : ((ords7.drop 3568).take 80).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L506 : G506.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_70 : ((ords5.drop 70).take 3).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1784 : ((ords7.drop 1784).take 24).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3399 : ((ords7.drop 3399).take 35).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L703 : G703.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_32 : ((ords5.drop 32).take 3).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L687 : G687.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L240 : G240.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L339 : G339.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L640 : G640.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_2_2_0 : ((ords2.drop 0).take 2).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_4_8_2_val : lookupRaw [2, 1, 3, 0] 8 = some 11570 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_275_val : lookupRaw [4, 1, 3, 0, 2, 5] 6 = some 9456 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_0_15 : tab 0 15 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_5_12 : tab 5 12 = 0 := by decide +kernel

end RC
