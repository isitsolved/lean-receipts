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
theorem S_7_1_4200 : ((ords7.drop 4200).take 600).all (checkEntry 1) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_804 : ((ords7.drop 804).take 60).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_193 : ((ords7.drop 193).take 7).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_3_495 : ((ords6.drop 495).take 26).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1005 : G1005.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3443 : ((ords7.drop 3443).take 16).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L776 : G776.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2996 : ((ords7.drop 2996).take 9).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L625 : G625.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_31 : ((ords5.drop 31).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L358 : G358.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1021 : G1021.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_8_13 : ((ords4.drop 13).take 1).all (checkEntry 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E178 : expand 17 3 9 [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (3, 0), (7, 0)] 398809 = some (G183 ++ (G184 ++ (G185 ++ (G186 ++ (G187 ++ (G188 ++ (G189 ++ (G190 ++ (G191 ++ (G192 ++ (G193 ++ (G194 ++ (G195 ++ (G196 ++ (G197 ++ (G198 ++ (G199 ++ []))))))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_652 : ((ords6.drop 652).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1224 : ((ords7.drop 1224).take 1).all (checkEntry 5) = true := by decide +kernel

end RC
