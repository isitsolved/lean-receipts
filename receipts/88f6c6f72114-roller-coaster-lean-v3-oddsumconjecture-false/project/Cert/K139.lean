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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7614 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem L1047 : G1047.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L599 : G599.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_4_392 : ((ords6.drop 392).take 11).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3857 : ((ords7.drop 3857).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_638 : ((ords6.drop 638).take 6).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1858 : ((ords7.drop 1858).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_2067 : ((ords7.drop 2067).take 2).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L211 : G211.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_7_52 : ((ords5.drop 52).take 2).all (checkEntry 7) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_421 : ((ords6.drop 421).take 2).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L652 : G652.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E120 : expand 17 3 6 [(2, 3), (4, 11), (0, 0), (5, 10), (1, 0), (3, 0)] 536793 = some (G566 ++ (G567 ++ ([(9, [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (5, 10), (7, 10), (1, 0), (3, 0)], 399833)] ++ ([(9, [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (5, 10), (7, 10), (1, 0), (3, 0)], 399065)] ++ ([(9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (7, 10), (1, 0), (3, 0)], 397273)] ++ ([(9, [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (7, 10), (1, 0), (3, 0)], 397273)] ++ (G568 ++ ([(9, [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (5, 10), (1, 0), (7, 8), (3, 0)], 399833)] ++ ([(9, [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (5, 10), (1, 0), (7, 8), (3, 0)], 399065)] ++ ([(9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (7, 8), (3, 0)], 397273)] ++ ([(9, [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (7, 8), (3, 0)], 397273)] ++ (G569 ++ ([(9, [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (5, 10), (1, 0), (3, 0), (7, 0)], 401369)] ++ ([(9, [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (5, 10), (1, 0), (3, 0), (7, 0)], 400601)] ++ ([(9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (3, 0), (7, 0)], 398809)] ++ ([(9, [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (3, 0), (7, 0)], 398809)] ++ (G570 ++ (G571 ++ ([(9, [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (5, 10), (7, 10), (1, 0), (3, 0)], 397273)] ++ (G572 ++ ([(9, [(2, 3), (6, 59), (8, 187), (4, 11), (0, 0), (5, 10), (1, 0), (7, 8), (3, 0)], 399065)] ++ ([(9, [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (7, 8), (3, 0)], 397273)] ++ ([(9, [(2, 3), (6, 59), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (7, 8), (3, 0)], 397273)] ++ (G573 ++ ([(9, [(2, 3), (6, 59), (8, 187), (4, 11), (0, 0), (5, 10), (1, 0), (3, 0), (7, 0)], 400601)] ++ ([(9, [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (3, 0), (7, 0)], 398809)] ++ ([(9, [(2, 3), (6, 59), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (3, 0), (7, 0)], 398809)] ++ (G574 ++ (G575 ++ (G576 ++ (G577 ++ []))))))))))))))))))))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E60 : expand 17 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0), (9, 0)] 251097 = some (G793 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L229 : G229.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E222 : expand 12 4 6 (mkSt [1, 3, 2, 5, 0, 4]) 8972 = some (G12 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L937 : G937.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
