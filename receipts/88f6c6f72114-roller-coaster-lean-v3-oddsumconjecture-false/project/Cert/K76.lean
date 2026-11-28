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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7637 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_6_5_174 : ((ords6.drop 174).take 6).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_303 : ((ords7.drop 303).take 46).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L322 : G322.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3600 : ((ords7.drop 3600).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L641 : G641.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L970 : G970.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E95 : expand 17 4 9 [(2, 3), (6, 59), (4, 11), (0, 0), (8, 170), (7, 42), (3, 2), (1, 0), (5, 0)] 397785 = some (G704 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3851 : ((ords7.drop 3851).take 6).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E131 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (7, 8), (3, 0), (11, 0)] 261369 = some (G449 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_262 : ((ords6.drop 262).take 11).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L573 : G573.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L470 : G470.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E204 : expand 17 3 6 [(5, 31), (3, 7), (0, 0), (2, 2), (1, 0), (4, 0)] 563417 = some (G30 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L45 : G45.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L349 : G349.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L917 : G917.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
