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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7606 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem L115 : G115.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1389 : ((ords7.drop 1389).take 81).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L662 : G662.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2864 : ((ords7.drop 2864).take 38).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2765 : ((ords7.drop 2765).take 28).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L676 : G676.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L912 : G912.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L461 : G461.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L644 : G644.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_2_9_0 : ((ords2.drop 0).take 1).all (checkEntry 9) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L433 : G433.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_7_9 : ((ords4.drop 9).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_4058 : ((ords7.drop 4058).take 982).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L462 : G462.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_4_18 : ((ords4.drop 18).take 6).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L936 : G936.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
