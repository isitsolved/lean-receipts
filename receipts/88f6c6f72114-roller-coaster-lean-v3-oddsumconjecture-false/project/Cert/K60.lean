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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7485 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_2_3751 : ((ords7.drop 3751).take 71).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2273 : ((ords7.drop 2273).take 21).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_4_42 : ((ords5.drop 42).take 13).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2155 : ((ords7.drop 2155).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3787 : ((ords7.drop 3787).take 26).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_377 : ((ords6.drop 377).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_691 : ((ords6.drop 691).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L498 : G498.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_323 : ((ords6.drop 323).take 67).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L99 : G99.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E126 : expand 17 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (5, 10), (1, 0), (7, 8), (3, 0)] 399065 = some (G491 ++ (G492 ++ (G493 ++ (G494 ++ (G495 ++ (G496 ++ (G497 ++ (G498 ++ (G499 ++ (G500 ++ (G501 ++ (G502 ++ (G503 ++ (G504 ++ (G505 ++ (G506 ++ (G507 ++ (G508 ++ (G509 ++ (G510 ++ (G511 ++ (G512 ++ (G513 ++ (G514 ++ [])))))))))))))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E21 : expand 17 3 6 [(2, 3), (4, 11), (0, 0), (3, 2), (5, 2), (1, 0)] 547033 = some (G948 ++ (G949 ++ (G950 ++ (G951 ++ (G952 ++ (G953 ++ (G954 ++ (G955 ++ [])))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E148 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (11, 138), (1, 0), (3, 0), (7, 0)] 257305 = some (G287 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L783 : G783.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_3_8_0 : ((ords3.drop 0).take 1).all (checkEntry 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_5_7_100_key : (ords5.drop 100).take 1 = [[4, 3, 0, 1, 2]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_4_8_3_key : (ords4.drop 3).take 1 = [[2, 1, 0, 3]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_279_val : lookupRaw [1, 4, 3, 5, 0, 2] 6 = some 9044 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_1_0 : tab 1 0 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_5_13 : tab 5 13 = 0 := by decide +kernel

end RC
