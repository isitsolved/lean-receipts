import Frankl78.RankBatchV49_04
import Frankl78.RankKeysV49
namespace Frankl78.Rank49
open CrownDomain48
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part07_v0 : valid (13,0,33,34,0,33,1) = true := by decide +kernel
private theorem part07_v1 : valid (13,0,35,35,0,35,1) = true := by decide +kernel
private theorem part07_v2 : valid (13,0,33,36,0,35,1) = true := by decide +kernel
private theorem part07_v3 : valid (14,0,35,36,0,36,1) = true := by decide +kernel
private theorem part07_v4 : valid (13,1,31,36,5,36,1) = true := by decide +kernel
private theorem part07_v5 : valid (13,0,35,37,0,35,1) = true := by decide +kernel
private theorem part07_v6 : valid (14,0,36,37,0,36,1) = true := by decide +kernel
private theorem part07_v7 : valid (13,1,31,37,6,36,1) = true := by decide +kernel
private theorem part07_v8 : valid (13,0,34,38,0,35,1) = true := by decide +kernel
private theorem part07_v9 : valid (13,0,37,38,0,38,1) = true := by decide +kernel
private theorem part07_v10 : valid (14,0,37,38,0,37,1) = true := by decide +kernel
private theorem part07_v11 : valid (13,1,32,38,5,36,1) = true := by decide +kernel
private theorem part07_v12 : valid (14,1,32,38,5,37,1) = true := by decide +kernel
private theorem part07_v13 : valid (13,1,31,38,6,36,1) = true := by decide +kernel

def part07 : List Key := [
  (13,0,33,34,0,33,1),
  (13,0,35,35,0,35,1),
  (13,0,33,36,0,35,1),
  (14,0,35,36,0,36,1),
  (13,1,31,36,5,36,1),
  (13,0,35,37,0,35,1),
  (14,0,36,37,0,36,1),
  (13,1,31,37,6,36,1),
  (13,0,34,38,0,35,1),
  (13,0,37,38,0,38,1),
  (14,0,37,38,0,37,1),
  (13,1,32,38,5,36,1),
  (14,1,32,38,5,37,1),
  (13,1,31,38,6,36,1)]

theorem part07_valid : part07.all valid = true := by
  simp only [part07, List.all_cons, List.all_nil, Bool.and_true, part07_v0,part07_v1,part07_v2,part07_v3,part07_v4,part07_v5,part07_v6,part07_v7,part07_v8,part07_v9,part07_v10,part07_v11,part07_v12,part07_v13]
#print axioms part07_valid
end Frankl78.Rank49
