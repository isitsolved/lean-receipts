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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7615 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_2_1250 : ((ords7.drop 1250).take 67).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L667 : G667.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_439 : ((ords7.drop 439).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_608 : ((ords6.drop 608).take 11).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E128 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (7, 8), (11, 8), (3, 0)] 263129 = some (G452 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_557 : ((ords6.drop 557).take 14).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3894 : ((ords7.drop 3894).take 9).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L335 : G335.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_483 : ((ords6.drop 483).take 6).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L678 : G678.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_60 : ((ords5.drop 60).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L975 : G975.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L13 : G13.all (fun x => search 12 (12 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_28 : ((ords5.drop 28).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L565 : G565.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L126 : G126.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
