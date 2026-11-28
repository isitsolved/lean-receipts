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
theorem S_7_2_2521 : ((ords7.drop 2521).take 77).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_2_911 : ((ords7.drop 911).take 66).all (checkEntry 2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_5_275 : ((ords6.drop 275).take 5).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_5_1985 : ((ords7.drop 1985).take 3).all (checkEntry 5) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_4293 : ((ords7.drop 4293).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L204 : G204.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L965 : G965.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L431 : G431.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E18 : expand 17 3 6 [(4, 15), (2, 3), (0, 0), (3, 2), (1, 0), (5, 0)] 553177 = some (G960 ++ (G961 ++ (G962 ++ (G963 ++ (G964 ++ (G965 ++ (G966 ++ (G967 ++ (G968 ++ (G969 ++ (G970 ++ (G971 ++ (G972 ++ []))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2966 : ((ords7.drop 2966).take 5).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1041 : G1041.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L1012 : G1012.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L72 : G72.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L319 : G319.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_161 : ((ords6.drop 161).take 1).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_6_6_275_key : (ords6.drop 275).take 1 = [[4, 1, 3, 0, 2, 5]] := by decide +kernel

set_option maxRecDepth 1000000 in
theorem B_5_7_45_val : lookupRaw [4, 1, 3, 0, 2] 7 = some 10800 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_0_0 : tab 0 0 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_3_11 : tab 3 11 = 0 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tab0_6_14 : tab 6 14 = 0 := by decide +kernel

end RC
