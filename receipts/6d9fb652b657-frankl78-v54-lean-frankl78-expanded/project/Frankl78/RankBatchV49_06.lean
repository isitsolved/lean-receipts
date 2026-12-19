import Frankl78.RankBatchV49_03
import Frankl78.RankKeysV49
namespace Frankl78.Rank49
open CrownDomain48
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part06_v0 : valid (13,0,32,34,0,34,1) = true := by decide +kernel
private theorem part06_v1 : valid (13,0,34,35,0,35,1) = true := by decide +kernel
private theorem part06_v2 : valid (13,0,33,36,0,34,1) = true := by decide +kernel
private theorem part06_v3 : valid (14,0,35,36,0,35,1) = true := by decide +kernel
private theorem part06_v4 : valid (13,1,31,36,5,35,1) = true := by decide +kernel
private theorem part06_v5 : valid (13,0,34,37,0,37,1) = true := by decide +kernel
private theorem part06_v6 : valid (14,0,35,37,0,37,1) = true := by decide +kernel
private theorem part06_v7 : valid (13,1,31,37,6,35,1) = true := by decide +kernel
private theorem part06_v8 : valid (13,0,33,38,0,38,1) = true := by decide +kernel
private theorem part06_v9 : valid (13,0,37,38,0,37,1) = true := by decide +kernel
private theorem part06_v10 : valid (14,0,36,38,0,38,1) = true := by decide +kernel
private theorem part06_v11 : valid (13,1,32,38,5,35,1) = true := by decide +kernel
private theorem part06_v12 : valid (13,1,33,38,5,38,1) = true := by decide +kernel
private theorem part06_v13 : valid (13,0,32,38,0,36,1) = true := by decide +kernel

def part06 : List Key := [
  (13,0,32,34,0,34,1),
  (13,0,34,35,0,35,1),
  (13,0,33,36,0,34,1),
  (14,0,35,36,0,35,1),
  (13,1,31,36,5,35,1),
  (13,0,34,37,0,37,1),
  (14,0,35,37,0,37,1),
  (13,1,31,37,6,35,1),
  (13,0,33,38,0,38,1),
  (13,0,37,38,0,37,1),
  (14,0,36,38,0,38,1),
  (13,1,32,38,5,35,1),
  (13,1,33,38,5,38,1),
  (13,0,32,38,0,36,1)]

theorem part06_valid : part06.all valid = true := by
  simp only [part06, List.all_cons, List.all_nil, Bool.and_true, part06_v0,part06_v1,part06_v2,part06_v3,part06_v4,part06_v5,part06_v6,part06_v7,part06_v8,part06_v9,part06_v10,part06_v11,part06_v12,part06_v13]
#print axioms part06_valid
end Frankl78.Rank49
