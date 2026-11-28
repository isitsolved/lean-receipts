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
theorem S_6_3_521 : ((ords6.drop 521).take 27).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_981 : ((ords7.drop 981).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1599 : ((ords7.drop 1599).take 48).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_4547 : ((ords7.drop 4547).take 21).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_4_0 : ((ords5.drop 0).take 13).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_399 : ((ords6.drop 399).take 21).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_52 : ((ords6.drop 52).take 7).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1037 : G1037.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_73 : ((ords5.drop 73).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_434 : ((ords6.drop 434).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L560 : G560.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L739 : G739.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L250 : G250.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L254 : G254.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_290 : ((ords6.drop 290).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_262_key : (ords6.drop 262).take 1 = [[3, 1, 0, 4, 5, 2]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_3_9_4_key : (ords3.drop 4).take 1 = [[0, 2, 1]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_262_val : lookupRaw [3, 1, 0, 4, 5, 2] 6 = some 9235 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_0_10 : tab 0 10 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_5_0 : tab 5 0 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem main_lookup : lookup [] 17 = some 667865 := by decide +kernel

end RC
