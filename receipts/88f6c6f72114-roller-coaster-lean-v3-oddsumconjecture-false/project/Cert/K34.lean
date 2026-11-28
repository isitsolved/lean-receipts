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
theorem S_7_1_2400 : ((ords7.drop 2400).take 600).all (checkEntry 1) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_2_3336 : ((ords7.drop 3336).take 73).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_68 : ((ords6.drop 68).take 6).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_3_258 : ((ords6.drop 258).take 26).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L622 : G622.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_0 : ((ords6.drop 0).take 11).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L361 : G361.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_323 : ((ords6.drop 323).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E134 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (7, 8), (11, 8), (3, 0)] 261209 = some (G445 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L968 : G968.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1043 : G1043.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L490 : G490.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_94 : ((ords5.drop 94).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L39 : G39.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L469 : G469.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_1_7_0 : ((ords1.drop 0).take 1).all (checkEntry 7) = true := by decide +kernel

end RC
