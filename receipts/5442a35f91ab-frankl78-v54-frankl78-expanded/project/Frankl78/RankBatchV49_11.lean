import Frankl78.RankBatchV49_08
import Frankl78.RankKeysV49
namespace Frankl78.Rank49
open CrownDomain48
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part11_v0 : valid (13,0,32,35,0,33,1) = true := by decide +kernel
private theorem part11_v1 : valid (13,1,30,35,5,33,1) = true := by decide +kernel
private theorem part11_v2 : valid (13,0,34,36,0,36,1) = true := by decide +kernel
private theorem part11_v3 : valid (13,1,30,36,5,35,1) = true := by decide +kernel
private theorem part11_v4 : valid (13,0,33,37,0,34,1) = true := by decide +kernel
private theorem part11_v5 : valid (13,0,36,37,0,37,1) = true := by decide +kernel
private theorem part11_v6 : valid (15,0,37,37,0,37,1) = true := by decide +kernel
private theorem part11_v7 : valid (13,1,32,37,5,36,1) = true := by decide +kernel
private theorem part11_v8 : valid (13,0,35,38,0,35,1) = true := by decide +kernel
private theorem part11_v9 : valid (14,0,34,38,0,38,1) = true := by decide +kernel
private theorem part11_v10 : valid (15,0,37,38,0,37,1) = true := by decide +kernel
private theorem part11_v11 : valid (13,1,32,38,6,36,1) = true := by decide +kernel
private theorem part11_v12 : valid (15,0,36,37,0,36,1) = true := by decide +kernel
private theorem part11_v13 : valid (13,1,31,38,5,38,1) = true := by decide +kernel

def part11 : List Key := [
  (13,0,32,35,0,33,1),
  (13,1,30,35,5,33,1),
  (13,0,34,36,0,36,1),
  (13,1,30,36,5,35,1),
  (13,0,33,37,0,34,1),
  (13,0,36,37,0,37,1),
  (15,0,37,37,0,37,1),
  (13,1,32,37,5,36,1),
  (13,0,35,38,0,35,1),
  (14,0,34,38,0,38,1),
  (15,0,37,38,0,37,1),
  (13,1,32,38,6,36,1),
  (15,0,36,37,0,36,1),
  (13,1,31,38,5,38,1)]

theorem part11_valid : part11.all valid = true := by
  simp only [part11, List.all_cons, List.all_nil, Bool.and_true, part11_v0,part11_v1,part11_v2,part11_v3,part11_v4,part11_v5,part11_v6,part11_v7,part11_v8,part11_v9,part11_v10,part11_v11,part11_v12,part11_v13]
#print axioms part11_valid
end Frankl78.Rank49
