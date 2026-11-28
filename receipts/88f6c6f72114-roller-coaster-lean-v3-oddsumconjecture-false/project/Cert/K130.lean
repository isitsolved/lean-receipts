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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7488 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem L777 : G777.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L172 : G172.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L971 : G971.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_5_15 : ((ords4.drop 15).take 7).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1767 : ((ords7.drop 1767).take 2).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_459 : ((ords7.drop 459).take 39).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_76 : ((ords5.drop 76).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_80 : ((ords6.drop 80).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_974 : ((ords7.drop 974).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E180 : expand 17 3 6 [(2, 3), (4, 11), (0, 0), (1, 0), (5, 8), (3, 0)] 538841 = some (G150 ++ (G151 ++ (G152 ++ ([(9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (1, 0), (5, 8), (3, 0)], 398297)] ++ (G153 ++ (G154 ++ (G155 ++ (G156 ++ (G157 ++ ([(9, [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (1, 0), (5, 8), (7, 8), (3, 0)], 399577)] ++ ([(9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (1, 0), (5, 8), (7, 8), (3, 0)], 397785)] ++ ([(9, [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (1, 0), (5, 8), (7, 8), (3, 0)], 397785)] ++ (G158 ++ ([(9, [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (1, 0), (5, 8), (3, 0), (7, 0)], 401881)] ++ ([(9, [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (1, 0), (5, 8), (3, 0), (7, 0)], 401113)] ++ ([(9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (1, 0), (5, 8), (3, 0), (7, 0)], 399321)] ++ ([(9, [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (1, 0), (5, 8), (3, 0), (7, 0)], 399321)] ++ (G159 ++ (G160 ++ (G161 ++ (G162 ++ (G163 ++ (G164 ++ (G165 ++ (G166 ++ (G167 ++ (G168 ++ (G169 ++ (G170 ++ (G171 ++ (G172 ++ (G173 ++ [])))))))))))))))))))))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_181 : ((ords6.drop 181).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E217 : expand 12 5 5 (mkSt [4, 1, 3, 0, 2]) 10800 = some (G17 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_8_14 : ((ords4.drop 14).take 1).all (checkEntry 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L899 : G899.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L458 : G458.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L942 : G942.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
