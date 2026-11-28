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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7632 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_6_4_472 : ((ords6.drop 472).take 13).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_233 : ((ords7.drop 233).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L200 : G200.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3325 : ((ords7.drop 3325).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L626 : G626.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L509 : G509.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L616 : G616.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3191 : ((ords7.drop 3191).take 7).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L391 : G391.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_87 : ((ords5.drop 87).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L437 : G437.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L332 : G332.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L590 : G590.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_109 : ((ords5.drop 109).take 11).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1038 : G1038.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L20 : G20.all (fun x => search 12 (12 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
