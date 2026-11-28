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
theorem L512 : G512.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L974 : G974.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4251 : ((ords7.drop 4251).take 5).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L869 : G869.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_80 : ((ords7.drop 80).take 50).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_600 : ((ords7.drop 600).take 46).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3279 : ((ords7.drop 3279).take 6).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L129 : G129.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_605 : ((ords6.drop 605).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_5_19 : ((ords5.drop 19).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_547 : ((ords6.drop 547).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_532 : ((ords6.drop 532).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L708 : G708.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L374 : G374.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L407 : G407.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem ords_len_5 : ords5.length = 120 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_141_val : lookupRaw [3, 1, 2, 5, 4, 0] 6 = some 8945 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_0_6 : tab 0 6 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_4_9 : tab 4 9 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_7_9 : tab 7 9 = 0 := by decide +kernel

end RC
