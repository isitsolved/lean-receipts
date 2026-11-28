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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7636 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_5_2_0 : ((ords5.drop 0).take 100).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_2_4091 : ((ords7.drop 4091).take 66).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L82 : G82.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_572 : ((ords6.drop 572).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L207 : G207.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3032 : ((ords7.drop 3032).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_517 : ((ords6.drop 517).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_5_6 : ((ords5.drop 6).take 7).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_5_110 : ((ords5.drop 110).take 6).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_427 : ((ords6.drop 427).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L174 : G174.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L192 : G192.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_541 : ((ords6.drop 541).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_260 : ((ords6.drop 260).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E86 : expand 17 3 9 [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (1, 0), (7, 32), (5, 0)] 397273 = some ([(12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (1, 0), (7, 32), (9, 32), (5, 0)], 252345)] ++ (G713 ++ (G714 ++ ([(12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (1, 0), (7, 32), (9, 32), (5, 0)], 250361)] ++ (G715 ++ (G716 ++ (G717 ++ ([(12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (1, 0), (7, 32), (5, 0), (9, 0)], 253241)] ++ ([(12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (11, 674), (1, 0), (7, 32), (5, 0), (9, 0)], 253337)] ++ ([(12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (1, 0), (11, 672), (7, 32), (5, 0), (9, 0)], 253369)] ++ (G718 ++ ([(12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (1, 0), (7, 32), (5, 0), (9, 0)], 251257)] ++ (G719 ++ (G720 ++ (G721 ++ (G722 ++ (G723 ++ []))))))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E96 : expand 17 3 9 [(2, 3), (6, 59), (8, 187), (4, 11), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0)] 399065 = some (G702 ++ (G703 ++ [])) := by decide +kernel

end RC
