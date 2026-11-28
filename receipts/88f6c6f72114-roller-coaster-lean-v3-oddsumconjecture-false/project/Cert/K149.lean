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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7592 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_2_2036 : ((ords7.drop 2036).take 75).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L670 : G670.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4063 : ((ords7.drop 4063).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_895 : ((ords7.drop 895).take 22).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_47 : ((ords5.drop 47).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3884 : ((ords7.drop 3884).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L381 : G381.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_2073 : ((ords7.drop 2073).take 2).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_64 : ((ords6.drop 64).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E182 : expand 17 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (1, 0), (5, 8), (7, 8), (3, 0)] 399577 = some (G147 ++ (G148 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L543 : G543.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E158 : expand 17 3 12 [(6, 63), (2, 3), (10, 955), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (11, 136), (3, 0), (7, 0)] 257337 = some (G274 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L841 : G841.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L162 : G162.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L191 : G191.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E133 : expand 17 2 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (7, 8), (3, 0), (11, 0)] 263417 = some (G446 ++ (G447 ++ [])) := by decide +kernel

end RC
