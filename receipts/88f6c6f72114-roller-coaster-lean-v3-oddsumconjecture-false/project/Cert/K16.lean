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
theorem S_6_3_49 : ((ords6.drop 49).take 26).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3813 : ((ords7.drop 3813).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1159 : ((ords7.drop 1159).take 23).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_4146 : ((ords7.drop 4146).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L71 : G71.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4146 : ((ords7.drop 4146).take 16).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L145 : G145.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E140 : expand 17 3 9 [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (5, 10), (1, 0), (3, 0), (7, 0)] 401369 = some (G396 ++ (G397 ++ (G398 ++ (G399 ++ (G400 ++ (G401 ++ (G402 ++ (G403 ++ (G404 ++ (G405 ++ (G406 ++ (G407 ++ (G408 ++ (G409 ++ (G410 ++ (G411 ++ [])))))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L141 : G141.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1009 : ((ords7.drop 1009).take 2).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L853 : G853.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L858 : G858.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_178 : ((ords6.drop 178).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_61 : ((ords5.drop 61).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L938 : G938.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_254 : ((ords6.drop 254).take 1).all (checkEntry 6) = true := by decide +kernel

end RC
