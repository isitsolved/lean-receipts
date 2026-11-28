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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7639 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem S_7_2_687 : ((ords7.drop 687).take 80).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_975 : ((ords7.drop 975).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_1023 : ((ords7.drop 1023).take 54).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_3_649 : ((ords6.drop 649).take 25).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_5_5_45 : ((ords5.drop 45).take 8).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_3958 : ((ords7.drop 3958).take 10).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L886 : G886.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L333 : G333.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E195 : expand 17 4 9 [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (1, 0), (7, 40), (3, 0), (5, 0)] 398297 = some (G73 ++ []) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_617 : ((ords6.drop 617).take 4).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L494 : G494.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1033 : G1033.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_8_16 : ((ords4.drop 16).take 1).all (checkEntry 8) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E160 : expand 17 3 9 [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (3, 0), (7, 0)] 398809 = some (G228 ++ (G229 ++ (G230 ++ (G231 ++ (G232 ++ (G233 ++ (G234 ++ (G235 ++ (G236 ++ (G237 ++ (G238 ++ ([(12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (11, 138), (1, 0), (3, 0), (7, 0)], 259385)] ++ ([(12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (11, 136), (3, 0), (7, 0)], 259417)] ++ ([(12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (3, 0), (11, 128), (7, 0)], 259641)] ++ ([(12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (3, 0), (7, 0), (11, 0)], 263705)] ++ (G239 ++ (G240 ++ ([(12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (11, 138), (1, 0), (3, 0), (7, 0)], 257401)] ++ ([(12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (11, 136), (3, 0), (7, 0)], 257433)] ++ ([(12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (3, 0), (11, 128), (7, 0)], 257657)] ++ (G241 ++ (G242 ++ (G243 ++ (G244 ++ (G245 ++ (G246 ++ (G247 ++ (G248 ++ (G249 ++ (G250 ++ (G251 ++ ([(12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (11, 136), (3, 0), (7, 0)], 259481)] ++ ([(12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)], 259705)] ++ ([(12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (3, 0), (7, 0), (11, 0)], 263769)] ++ (G252 ++ (G253 ++ (G254 ++ ([(12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (11, 136), (3, 0), (7, 0)], 257497)] ++ ([(12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)], 257721)] ++ (G255 ++ (G256 ++ (G257 ++ (G258 ++ (G259 ++ (G260 ++ (G261 ++ (G262 ++ (G263 ++ (G264 ++ (G265 ++ (G266 ++ (G267 ++ (G268 ++ (G269 ++ (G270 ++ (G271 ++ (G272 ++ []))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L633 : G633.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L892 : G892.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
