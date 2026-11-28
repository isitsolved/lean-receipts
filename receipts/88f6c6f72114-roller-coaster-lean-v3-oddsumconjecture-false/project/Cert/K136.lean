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
theorem L854 : G854.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L576 : G576.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_3_466 : ((ords6.drop 466).take 29).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_4170 : ((ords7.drop 4170).take 69).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_7_10 : ((ords4.drop 10).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_934 : ((ords7.drop 934).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_584 : ((ords6.drop 584).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3509 : ((ords7.drop 3509).take 29).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1722 : ((ords7.drop 1722).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_33 : ((ords5.drop 33).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L447 : G447.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L307 : G307.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E201 : expand 17 3 6 [(2, 3), (0, 0), (4, 10), (1, 0), (3, 0), (5, 0)] 555225 = some (G35 ++ (G36 ++ (G37 ++ (G38 ++ (G39 ++ []))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L723 : G723.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E231 : expand 12 4 6 (mkSt [4, 0, 5, 2, 3, 1]) 8972 = some (G2 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_699 : ((ords6.drop 699).take 21).all (checkEntry 4) = true := by decide +kernel

end RC
