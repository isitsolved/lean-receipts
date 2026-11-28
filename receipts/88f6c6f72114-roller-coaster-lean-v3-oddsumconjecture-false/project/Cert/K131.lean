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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7605 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem L796 : G796.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L258 : G258.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1031 : G1031.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_5_24 : ((ords5.drop 24).take 7).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_4011 : ((ords7.drop 4011).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2817 : ((ords7.drop 2817).take 9).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_125 : ((ords6.drop 125).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_571 : ((ords6.drop 571).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L214 : G214.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_65 : ((ords5.drop 65).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L755 : G755.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L480 : G480.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_582 : ((ords6.drop 582).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1034 : G1034.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L605 : G605.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_2_6_0 : ((ords2.drop 0).take 2).all (checkEntry 6) = true := by decide +kernel

end RC
