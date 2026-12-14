import Frankl78.RankBatchV49_02
import Frankl78.RankKeysV49
namespace Frankl78.Rank49
open CrownDomain48
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part05_v0 : valid (13,0,32,34,0,33,1) = true := by decide +kernel
private theorem part05_v1 : valid (13,0,34,35,0,34,1) = true := by decide +kernel
private theorem part05_v2 : valid (13,0,33,36,0,33,1) = true := by decide +kernel
private theorem part05_v3 : valid (14,0,34,36,0,36,1) = true := by decide +kernel
private theorem part05_v4 : valid (13,1,31,36,5,34,1) = true := by decide +kernel
private theorem part05_v5 : valid (13,0,34,37,0,36,1) = true := by decide +kernel
private theorem part05_v6 : valid (14,0,35,37,0,36,1) = true := by decide +kernel
private theorem part05_v7 : valid (13,1,31,37,6,34,1) = true := by decide +kernel
private theorem part05_v8 : valid (13,0,33,38,0,37,1) = true := by decide +kernel
private theorem part05_v9 : valid (13,0,36,38,0,38,1) = true := by decide +kernel
private theorem part05_v10 : valid (14,0,36,38,0,37,1) = true := by decide +kernel
private theorem part05_v11 : valid (13,1,31,38,7,35,1) = true := by decide +kernel
private theorem part05_v12 : valid (13,1,33,38,5,37,1) = true := by decide +kernel
private theorem part05_v13 : valid (14,1,32,37,5,35,1) = true := by decide +kernel
private theorem part05_v14 : valid (14,1,33,38,5,35,1) = true := by decide +kernel

def part05 : List Key := [
  (13,0,32,34,0,33,1),
  (13,0,34,35,0,34,1),
  (13,0,33,36,0,33,1),
  (14,0,34,36,0,36,1),
  (13,1,31,36,5,34,1),
  (13,0,34,37,0,36,1),
  (14,0,35,37,0,36,1),
  (13,1,31,37,6,34,1),
  (13,0,33,38,0,37,1),
  (13,0,36,38,0,38,1),
  (14,0,36,38,0,37,1),
  (13,1,31,38,7,35,1),
  (13,1,33,38,5,37,1),
  (14,1,32,37,5,35,1),
  (14,1,33,38,5,35,1)]

theorem part05_valid : part05.all valid = true := by
  simp only [part05, List.all_cons, List.all_nil, Bool.and_true, part05_v0,part05_v1,part05_v2,part05_v3,part05_v4,part05_v5,part05_v6,part05_v7,part05_v8,part05_v9,part05_v10,part05_v11,part05_v12,part05_v13,part05_v14]
#print axioms part05_valid
end Frankl78.Rank49
