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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7552 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_6_2_512 : ((ords6.drop 512).take 75).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3699 : ((ords7.drop 3699).take 21).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_969 : ((ords7.drop 969).take 20).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_4055 : ((ords7.drop 4055).take 19).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4379 : ((ords7.drop 4379).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_75 : ((ords6.drop 75).take 9).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1754 : ((ords7.drop 1754).take 6).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_268 : ((ords6.drop 268).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L888 : G888.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L890 : G890.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E64 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (7, 34), (1, 0), (9, 32), (5, 0)] 252281 = some (G777 ++ (G778 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L727 : G727.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L438 : G438.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E165 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (11, 138), (1, 0), (3, 0), (7, 0)] 257401 = some (G223 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_13 : ((ords5.drop 13).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_1_6_0 : ((ords1.drop 0).take 1).all (checkEntry 6) = true := by decide +kernel

end RC
