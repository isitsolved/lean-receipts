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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7569 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_6_2_335 : ((ords6.drop 335).take 89).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_3669 : ((ords7.drop 3669).take 30).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_898 : ((ords7.drop 898).take 25).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_4008 : ((ords7.drop 4008).take 26).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4116 : ((ords7.drop 4116).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_17 : ((ords5.drop 17).take 3).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1122 : ((ords7.drop 1122).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_59 : ((ords6.drop 59).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L144 : G144.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L359 : G359.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E68 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (7, 34), (1, 0), (5, 0), (9, 0)] 253177 = some (G771 ++ (G772 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_101 : ((ords5.drop 101).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E10 : expand 17 3 6 [(5, 31), (2, 3), (3, 3), (4, 3), (0, 0), (1, 0)] 555225 = some (G991 ++ (G992 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E26 : expand 17 3 9 [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (7, 42), (3, 2), (1, 0), (5, 0)] 400345 = some (G915 ++ (G916 ++ (G917 ++ []))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E197 : expand 17 3 6 [(2, 3), (5, 27), (0, 0), (4, 10), (1, 0), (3, 0)] 549081 = some (G64 ++ (G65 ++ (G66 ++ (G67 ++ [])))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_2_100 : ((ords5.drop 100).take 20).all (checkEntry 2) = true := by decide +kernel

end RC
