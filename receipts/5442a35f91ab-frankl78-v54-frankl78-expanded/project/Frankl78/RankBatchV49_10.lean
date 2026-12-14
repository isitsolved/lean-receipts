import Frankl78.RankBatchV49_07
import Frankl78.RankKeysV49
namespace Frankl78.Rank49
open CrownDomain48
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part10_v0 : valid (14,0,34,34,0,34,1) = true := by decide +kernel
private theorem part10_v1 : valid (14,0,35,35,0,35,1) = true := by decide +kernel
private theorem part10_v2 : valid (13,0,34,36,0,35,1) = true := by decide +kernel
private theorem part10_v3 : valid (13,1,30,36,5,34,1) = true := by decide +kernel
private theorem part10_v4 : valid (13,0,32,37,0,37,1) = true := by decide +kernel
private theorem part10_v5 : valid (13,0,36,37,0,36,1) = true := by decide +kernel
private theorem part10_v6 : valid (15,0,36,37,0,37,1) = true := by decide +kernel
private theorem part10_v7 : valid (13,1,32,37,5,35,1) = true := by decide +kernel
private theorem part10_v8 : valid (13,0,34,38,0,38,1) = true := by decide +kernel
private theorem part10_v9 : valid (14,0,34,38,0,37,1) = true := by decide +kernel
private theorem part10_v10 : valid (15,0,36,38,0,38,1) = true := by decide +kernel
private theorem part10_v11 : valid (13,1,32,38,6,35,1) = true := by decide +kernel
private theorem part10_v12 : valid (14,1,33,38,5,38,1) = true := by decide +kernel
private theorem part10_v13 : valid (13,1,31,38,6,37,1) = true := by decide +kernel

def part10 : List Key := [
  (14,0,34,34,0,34,1),
  (14,0,35,35,0,35,1),
  (13,0,34,36,0,35,1),
  (13,1,30,36,5,34,1),
  (13,0,32,37,0,37,1),
  (13,0,36,37,0,36,1),
  (15,0,36,37,0,37,1),
  (13,1,32,37,5,35,1),
  (13,0,34,38,0,38,1),
  (14,0,34,38,0,37,1),
  (15,0,36,38,0,38,1),
  (13,1,32,38,6,35,1),
  (14,1,33,38,5,38,1),
  (13,1,31,38,6,37,1)]

theorem part10_valid : part10.all valid = true := by
  simp only [part10, List.all_cons, List.all_nil, Bool.and_true, part10_v0,part10_v1,part10_v2,part10_v3,part10_v4,part10_v5,part10_v6,part10_v7,part10_v8,part10_v9,part10_v10,part10_v11,part10_v12,part10_v13]
#print axioms part10_valid
end Frankl78.Rank49
