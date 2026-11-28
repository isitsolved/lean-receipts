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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7634 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_6_4_424 : ((ords6.drop 424).take 15).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1035 : G1035.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_159 : ((ords6.drop 159).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1227 : ((ords7.drop 1227).take 2).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2420 : ((ords7.drop 2420).take 203).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1088 : ((ords7.drop 1088).take 23).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L197 : G197.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_660 : ((ords6.drop 660).take 7).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L152 : G152.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E207 : expand 12 6 3 (mkSt [2, 1, 0]) 12763 = some (G27 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_341 : ((ords6.drop 341).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_147 : ((ords6.drop 147).take 2).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L367 : G367.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L168 : G168.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_7_7 : ((ords4.drop 7).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E19 : expand 17 3 6 [(5, 31), (2, 3), (4, 11), (0, 0), (3, 2), (1, 0)] 561369 = some (G958 ++ (G959 ++ [])) := by decide +kernel

end RC
