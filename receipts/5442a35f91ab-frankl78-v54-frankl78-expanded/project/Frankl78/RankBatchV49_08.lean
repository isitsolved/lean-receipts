import Frankl78.RankBatchV49_05
import Frankl78.RankKeysV49
namespace Frankl78.Rank49
open CrownDomain48
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part08_v0 : valid (13,0,33,34,0,34,1) = true := by decide +kernel
private theorem part08_v1 : valid (14,0,34,35,0,34,1) = true := by decide +kernel
private theorem part08_v2 : valid (13,0,33,36,0,36,1) = true := by decide +kernel
private theorem part08_v3 : valid (14,0,36,36,0,36,1) = true := by decide +kernel
private theorem part08_v4 : valid (13,0,32,37,0,35,1) = true := by decide +kernel
private theorem part08_v5 : valid (13,0,35,37,0,36,1) = true := by decide +kernel
private theorem part08_v6 : valid (14,0,36,37,0,37,1) = true := by decide +kernel
private theorem part08_v7 : valid (13,1,31,37,6,37,1) = true := by decide +kernel
private theorem part08_v8 : valid (13,0,34,38,0,36,1) = true := by decide +kernel
private theorem part08_v9 : valid (13,0,38,38,0,38,1) = true := by decide +kernel
private theorem part08_v10 : valid (14,0,37,38,0,38,1) = true := by decide +kernel
private theorem part08_v11 : valid (13,1,32,38,5,37,1) = true := by decide +kernel
private theorem part08_v12 : valid (14,1,33,38,5,36,1) = true := by decide +kernel
private theorem part08_v13 : valid (13,1,31,38,7,36,1) = true := by decide +kernel

def part08 : List Key := [
  (13,0,33,34,0,34,1),
  (14,0,34,35,0,34,1),
  (13,0,33,36,0,36,1),
  (14,0,36,36,0,36,1),
  (13,0,32,37,0,35,1),
  (13,0,35,37,0,36,1),
  (14,0,36,37,0,37,1),
  (13,1,31,37,6,37,1),
  (13,0,34,38,0,36,1),
  (13,0,38,38,0,38,1),
  (14,0,37,38,0,38,1),
  (13,1,32,38,5,37,1),
  (14,1,33,38,5,36,1),
  (13,1,31,38,7,36,1)]

theorem part08_valid : part08.all valid = true := by
  simp only [part08, List.all_cons, List.all_nil, Bool.and_true, part08_v0,part08_v1,part08_v2,part08_v3,part08_v4,part08_v5,part08_v6,part08_v7,part08_v8,part08_v9,part08_v10,part08_v11,part08_v12,part08_v13]
#print axioms part08_valid
end Frankl78.Rank49
