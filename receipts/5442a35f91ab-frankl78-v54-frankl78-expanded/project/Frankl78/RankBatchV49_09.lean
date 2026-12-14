import Frankl78.RankBatchV49_06
import Frankl78.RankKeysV49
namespace Frankl78.Rank49
open CrownDomain48
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part09_v0 : valid (13,0,34,34,0,34,1) = true := by decide +kernel
private theorem part09_v1 : valid (14,0,34,35,0,35,1) = true := by decide +kernel
private theorem part09_v2 : valid (13,0,34,36,0,34,1) = true := by decide +kernel
private theorem part09_v3 : valid (15,0,36,36,0,36,1) = true := by decide +kernel
private theorem part09_v4 : valid (13,0,32,37,0,36,1) = true := by decide +kernel
private theorem part09_v5 : valid (13,0,35,37,0,37,1) = true := by decide +kernel
private theorem part09_v6 : valid (14,0,37,37,0,37,1) = true := by decide +kernel
private theorem part09_v7 : valid (13,1,32,37,5,34,1) = true := by decide +kernel
private theorem part09_v8 : valid (13,0,34,38,0,37,1) = true := by decide +kernel
private theorem part09_v9 : valid (14,0,34,38,0,36,1) = true := by decide +kernel
private theorem part09_v10 : valid (14,0,38,38,0,38,1) = true := by decide +kernel
private theorem part09_v11 : valid (13,1,32,38,5,38,1) = true := by decide +kernel
private theorem part09_v12 : valid (14,1,33,38,5,37,1) = true := by decide +kernel
private theorem part09_v13 : valid (13,1,31,38,5,37,1) = true := by decide +kernel

def part09 : List Key := [
  (13,0,34,34,0,34,1),
  (14,0,34,35,0,35,1),
  (13,0,34,36,0,34,1),
  (15,0,36,36,0,36,1),
  (13,0,32,37,0,36,1),
  (13,0,35,37,0,37,1),
  (14,0,37,37,0,37,1),
  (13,1,32,37,5,34,1),
  (13,0,34,38,0,37,1),
  (14,0,34,38,0,36,1),
  (14,0,38,38,0,38,1),
  (13,1,32,38,5,38,1),
  (14,1,33,38,5,37,1),
  (13,1,31,38,5,37,1)]

theorem part09_valid : part09.all valid = true := by
  simp only [part09, List.all_cons, List.all_nil, Bool.and_true, part09_v0,part09_v1,part09_v2,part09_v3,part09_v4,part09_v5,part09_v6,part09_v7,part09_v8,part09_v9,part09_v10,part09_v11,part09_v12,part09_v13]
#print axioms part09_valid
end Frankl78.Rank49
