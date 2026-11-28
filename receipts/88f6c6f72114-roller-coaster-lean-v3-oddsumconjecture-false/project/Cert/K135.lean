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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7626 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem L851 : G851.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L575 : G575.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_3_333 : ((ords6.drop 333).take 29).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_344 : ((ords6.drop 344).take 29).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L945 : G945.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3438 : ((ords7.drop 3438).take 25).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_551 : ((ords6.drop 551).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3060 : ((ords7.drop 3060).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_416 : ((ords6.drop 416).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_84 : ((ords5.drop 84).take 3).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E173 : expand 17 4 9 [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (5, 10), (7, 10), (1, 0), (3, 0)] 397273 = some (G213 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_336 : ((ords6.drop 336).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_25 : ((ords5.drop 25).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E81 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (1, 0), (7, 32), (5, 0), (9, 0)] 253145 = some (G728 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L75 : G75.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E103 : expand 17 3 6 [(2, 3), (5, 27), (0, 0), (4, 10), (3, 2), (1, 0)] 553177 = some (G688 ++ []) := by decide +kernel

end RC
