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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7498 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_3_2547 : ((ords7.drop 2547).take 57).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1022 : G1022.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L311 : G311.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_4_72 : ((ords5.drop 72).take 13).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_309 : ((ords6.drop 309).take 11).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E157 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (3, 0), (7, 0), (11, 0)] 261689 = some (G275 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L875 : G875.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E138 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (7, 8), (3, 0), (11, 0)] 263449 = some (G413 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_170 : ((ords6.drop 170).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E141 : expand 17 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (5, 10), (1, 0), (3, 0), (7, 0)] 400601 = some (G351 ++ (G352 ++ (G353 ++ (G354 ++ (G355 ++ (G356 ++ (G357 ++ (G358 ++ (G359 ++ (G360 ++ (G361 ++ (G362 ++ (G363 ++ (G364 ++ (G365 ++ (G366 ++ (G367 ++ (G368 ++ (G369 ++ (G370 ++ (G371 ++ (G372 ++ (G373 ++ (G374 ++ (G375 ++ ([(12, [(10, 1023), (6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)], 259865)] ++ (G376 ++ (G377 ++ (G378 ++ (G379 ++ (G380 ++ (G381 ++ (G382 ++ (G383 ++ (G384 ++ (G385 ++ (G386 ++ (G387 ++ (G388 ++ (G389 ++ (G390 ++ (G391 ++ (G392 ++ (G393 ++ (G394 ++ (G395 ++ [])))))))))))))))))))))))))))))))))))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_67 : ((ords5.drop 67).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1222 : ((ords7.drop 1222).take 2).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L638 : G638.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_553 : ((ords6.drop 553).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L816 : G816.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_3_2_0 : ((ords3.drop 0).take 6).all (checkEntry 2) = true := by decide +kernel

end RC
