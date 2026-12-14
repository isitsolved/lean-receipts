import Frankl78.RankBatchV49_00
import Frankl78.RankKeysV49
namespace Frankl78.Rank49
open CrownDomain48
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part03_v0 : valid (13,0,33,33,0,33,1) = true := by decide +kernel
private theorem part03_v1 : valid (13,0,33,35,0,34,1) = true := by decide +kernel
private theorem part03_v2 : valid (13,0,32,36,0,35,1) = true := by decide +kernel
private theorem part03_v3 : valid (14,0,34,36,0,34,1) = true := by decide +kernel
private theorem part03_v4 : valid (13,1,30,36,6,36,1) = true := by decide +kernel
private theorem part03_v5 : valid (13,0,34,37,0,34,1) = true := by decide +kernel
private theorem part03_v6 : valid (14,0,34,37,0,37,1) = true := by decide +kernel
private theorem part03_v7 : valid (13,1,31,37,5,36,1) = true := by decide +kernel
private theorem part03_v8 : valid (13,0,33,38,0,35,1) = true := by decide +kernel
private theorem part03_v9 : valid (13,0,36,38,0,36,1) = true := by decide +kernel
private theorem part03_v10 : valid (14,0,35,38,0,38,1) = true := by decide +kernel
private theorem part03_v11 : valid (13,1,31,38,5,36,1) = true := by decide +kernel
private theorem part03_v12 : valid (13,1,33,38,5,35,1) = true := by decide +kernel
private theorem part03_v13 : valid (13,1,30,37,6,36,1) = true := by decide +kernel
private theorem part03_v14 : valid (14,1,32,38,5,38,1) = true := by decide +kernel

def part03 : List Key := [
  (13,0,33,33,0,33,1),
  (13,0,33,35,0,34,1),
  (13,0,32,36,0,35,1),
  (14,0,34,36,0,34,1),
  (13,1,30,36,6,36,1),
  (13,0,34,37,0,34,1),
  (14,0,34,37,0,37,1),
  (13,1,31,37,5,36,1),
  (13,0,33,38,0,35,1),
  (13,0,36,38,0,36,1),
  (14,0,35,38,0,38,1),
  (13,1,31,38,5,36,1),
  (13,1,33,38,5,35,1),
  (13,1,30,37,6,36,1),
  (14,1,32,38,5,38,1)]

theorem part03_valid : part03.all valid = true := by
  simp only [part03, List.all_cons, List.all_nil, Bool.and_true, part03_v0,part03_v1,part03_v2,part03_v3,part03_v4,part03_v5,part03_v6,part03_v7,part03_v8,part03_v9,part03_v10,part03_v11,part03_v12,part03_v13,part03_v14]
#print axioms part03_valid
end Frankl78.Rank49
