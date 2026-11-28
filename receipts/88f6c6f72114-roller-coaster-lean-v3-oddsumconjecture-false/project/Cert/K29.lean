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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7494 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_6_6_435 : ((ords6.drop 435).take 93).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_64 : ((ords6.drop 64).take 11).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1979 : ((ords7.drop 1979).take 2).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L304 : G304.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_2880 : ((ords7.drop 2880).take 23).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_95 : ((ords6.drop 95).take 13).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_0 : ((ords5.drop 0).take 3).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E59 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (11, 674), (7, 34), (1, 0), (5, 0), (9, 0)] 253177 = some (G794 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_143 : ((ords6.drop 143).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L925 : G925.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E48 : expand 17 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (11, 674), (7, 34), (9, 34), (1, 0), (5, 0)] 252345 = some (G809 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E13 : expand 17 3 6 [(2, 3), (5, 27), (3, 3), (0, 0), (4, 2), (1, 0)] 547033 = some (G985 ++ (G986 ++ [])) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L327 : G327.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1052 : G1052.all (fun x => search 12 (12 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1022 : ((ords7.drop 1022).take 1).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L806 : G806.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
