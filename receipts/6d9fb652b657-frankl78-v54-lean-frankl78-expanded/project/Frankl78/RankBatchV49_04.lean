import Frankl78.RankBatchV49_01
import Frankl78.RankKeysV49
namespace Frankl78.Rank49
open CrownDomain48
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part04_v0 : valid (13,0,32,34,0,32,1) = true := by decide +kernel
private theorem part04_v1 : valid (13,0,33,35,0,35,1) = true := by decide +kernel
private theorem part04_v2 : valid (13,0,32,36,0,36,1) = true := by decide +kernel
private theorem part04_v3 : valid (14,0,34,36,0,35,1) = true := by decide +kernel
private theorem part04_v4 : valid (13,1,31,36,5,33,1) = true := by decide +kernel
private theorem part04_v5 : valid (13,0,34,37,0,35,1) = true := by decide +kernel
private theorem part04_v6 : valid (14,0,35,37,0,35,1) = true := by decide +kernel
private theorem part04_v7 : valid (13,1,31,37,5,37,1) = true := by decide +kernel
private theorem part04_v8 : valid (13,0,33,38,0,36,1) = true := by decide +kernel
private theorem part04_v9 : valid (13,0,36,38,0,37,1) = true := by decide +kernel
private theorem part04_v10 : valid (14,0,36,38,0,36,1) = true := by decide +kernel
private theorem part04_v11 : valid (13,1,31,38,6,35,1) = true := by decide +kernel
private theorem part04_v12 : valid (13,1,33,38,5,36,1) = true := by decide +kernel
private theorem part04_v13 : valid (13,1,30,37,5,37,1) = true := by decide +kernel
private theorem part04_v14 : valid (14,1,32,38,6,38,1) = true := by decide +kernel

def part04 : List Key := [
  (13,0,32,34,0,32,1),
  (13,0,33,35,0,35,1),
  (13,0,32,36,0,36,1),
  (14,0,34,36,0,35,1),
  (13,1,31,36,5,33,1),
  (13,0,34,37,0,35,1),
  (14,0,35,37,0,35,1),
  (13,1,31,37,5,37,1),
  (13,0,33,38,0,36,1),
  (13,0,36,38,0,37,1),
  (14,0,36,38,0,36,1),
  (13,1,31,38,6,35,1),
  (13,1,33,38,5,36,1),
  (13,1,30,37,5,37,1),
  (14,1,32,38,6,38,1)]

theorem part04_valid : part04.all valid = true := by
  simp only [part04, List.all_cons, List.all_nil, Bool.and_true, part04_v0,part04_v1,part04_v2,part04_v3,part04_v4,part04_v5,part04_v6,part04_v7,part04_v8,part04_v9,part04_v10,part04_v11,part04_v12,part04_v13,part04_v14]
#print axioms part04_valid
end Frankl78.Rank49
