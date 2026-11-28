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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7618 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_6_2_424 : ((ords6.drop 424).take 88).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_3_1923 : ((ords7.drop 1923).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1140 : ((ords7.drop 1140).take 9).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_2060 : ((ords7.drop 2060).take 2).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L138 : G138.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L903 : G903.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_105 : ((ords6.drop 105).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L528 : G528.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L706 : G706.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_3_6_0 : ((ords3.drop 0).take 3).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_22 : ((ords5.drop 22).take 1).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_6_68 : ((ords5.drop 68).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L249 : G249.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L183 : G183.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E28 : expand 17 3 9 [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (1, 0), (5, 0)] 397785 = some (G887 ++ (G888 ++ (G889 ++ (G890 ++ (G891 ++ (G892 ++ (G893 ++ (G894 ++ ([(12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (11, 554), (3, 2), (1, 0), (9, 32), (5, 0)], 253817)] ++ ([(12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (11, 546), (1, 0), (9, 32), (5, 0)], 253913)] ++ ([(12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (1, 0), (11, 544), (9, 32), (5, 0)], 253945)] ++ (G895 ++ ([(12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (11, 554), (3, 2), (1, 0), (9, 32), (5, 0)], 251833)] ++ ([(12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (11, 546), (1, 0), (9, 32), (5, 0)], 251929)] ++ (G896 ++ (G897 ++ (G898 ++ (G899 ++ (G900 ++ (G901 ++ ([(12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (11, 554), (3, 2), (1, 0), (5, 0), (9, 0)], 254713)] ++ ([(12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (11, 546), (1, 0), (5, 0), (9, 0)], 254809)] ++ (G902 ++ (G903 ++ ([(12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (11, 554), (3, 2), (1, 0), (5, 0), (9, 0)], 252729)] ++ (G904 ++ (G905 ++ (G906 ++ (G907 ++ []))))))))))))))))))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_176 : ((ords6.drop 176).take 1).all (checkEntry 6) = true := by decide +kernel

end RC
