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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7586 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_5_5_53 : ((ords5.drop 53).take 9).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L978 : G978.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4442 : ((ords7.drop 4442).take 31).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_30 : ((ords5.drop 30).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_349 : ((ords7.drop 349).take 19).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3012 : ((ords7.drop 3012).take 6).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L923 : G923.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_73 : ((ords5.drop 73).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L582 : G582.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E52 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (7, 34), (1, 0), (9, 32), (5, 0)] 252185 = some (G803 ++ (G804 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L949 : G949.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_2_7_0 : ((ords2.drop 0).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E85 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (1, 0), (7, 32), (5, 0), (9, 0)] 251161 = some (G724 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L979 : G979.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E221 : expand 12 4 6 (mkSt [3, 1, 2, 5, 4, 0]) 8945 = some (G13 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L220 : G220.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
