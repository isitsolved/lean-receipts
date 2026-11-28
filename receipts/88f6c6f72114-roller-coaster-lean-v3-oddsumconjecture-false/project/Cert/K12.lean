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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7486 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_6_1_0 : ((ords6.drop 0).take 600).all (checkEntry 1) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3497 : ((ords7.drop 3497).take 23).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_874 : ((ords7.drop 874).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3903 : ((ords7.drop 3903).take 54).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4004 : ((ords7.drop 4004).take 7).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1045 : G1045.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_294 : ((ords6.drop 294).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_115 : ((ords5.drop 115).take 3).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_2030 : ((ords7.drop 2030).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L716 : G716.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_8_8 : ((ords4.drop 8).take 1).all (checkEntry 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_432 : ((ords6.drop 432).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_310 : ((ords6.drop 310).take 8).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_70 : ((ords5.drop 70).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_583 : ((ords6.drop 583).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem ords_eq_4 : allOrds 4 = ords4 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_0_8 : tab 0 8 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_4_14 : tab 4 14 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_7_14 : tab 7 14 = 0 := by decide +kernel

end RC
