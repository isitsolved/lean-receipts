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

/-! Kernel checks. `tools/gen_cert.py` makes this file. The cost is 7577 nodes. -/

namespace RC

set_option maxRecDepth 1000000 in
theorem L769 : G769.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L66 : G66.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L492 : G492.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L54 : G54.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_6_6_653 : ((ords6.drop 653).take 67).all (checkEntry 6) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L763 : G763.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_7_4_2958 : ((ords7.drop 2958).take 8).all (checkEntry 4) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L646 : G646.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L906 : G906.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L309 : G309.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L794 : G794.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L753 : G753.all (fun x => search 17 (17 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem S_4_3_0 : ((ords4.drop 0).take 24).all (checkEntry 3) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E44 : expand 17 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0)] 399065 = some (G828 ++ (G829 ++ (G830 ++ (G831 ++ (G832 ++ (G833 ++ (G834 ++ (G835 ++ (G836 ++ (G837 ++ (G838 ++ (G839 ++ (G840 ++ (G841 ++ (G842 ++ (G843 ++ (G844 ++ (G845 ++ [])))))))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem E74 : expand 17 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (3, 2), (1, 0), (7, 32), (5, 0)] 399065 = some (G749 ++ (G750 ++ (G751 ++ (G752 ++ (G753 ++ (G754 ++ (G755 ++ (G756 ++ (G757 ++ (G758 ++ (G759 ++ (G760 ++ (G761 ++ []))))))))))))) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem L26 : G26.all (fun x => search 12 (12 - x.1) x.1 x.2.1 x.2.2) = true := by decide +kernel

end RC
