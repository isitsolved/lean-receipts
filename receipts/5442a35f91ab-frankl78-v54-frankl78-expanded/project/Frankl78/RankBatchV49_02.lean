import Frankl78.RankKeysV49
namespace Frankl78.Rank49
open CrownDomain48
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part02_v0 : valid (13,0,32,33,0,33,1) = true := by decide +kernel
private theorem part02_v1 : valid (13,0,33,35,0,33,1) = true := by decide +kernel
private theorem part02_v2 : valid (13,0,32,36,0,34,1) = true := by decide +kernel
private theorem part02_v3 : valid (13,0,36,36,0,36,1) = true := by decide +kernel
private theorem part02_v4 : valid (13,1,30,36,6,35,1) = true := by decide +kernel
private theorem part02_v5 : valid (13,0,33,37,0,37,1) = true := by decide +kernel
private theorem part02_v6 : valid (14,0,34,37,0,36,1) = true := by decide +kernel
private theorem part02_v7 : valid (13,1,31,37,5,35,1) = true := by decide +kernel
private theorem part02_v8 : valid (14,1,32,37,5,37,1) = true := by decide +kernel
private theorem part02_v9 : valid (13,0,35,38,0,38,1) = true := by decide +kernel
private theorem part02_v10 : valid (14,0,35,38,0,37,1) = true := by decide +kernel
private theorem part02_v11 : valid (13,1,31,38,5,35,1) = true := by decide +kernel
private theorem part02_v12 : valid (13,1,33,38,5,34,1) = true := by decide +kernel
private theorem part02_v13 : valid (13,1,30,37,5,36,1) = true := by decide +kernel
private theorem part02_v14 : valid (14,1,32,38,6,37,1) = true := by decide +kernel

def part02 : List Key := [
  (13,0,32,33,0,33,1),
  (13,0,33,35,0,33,1),
  (13,0,32,36,0,34,1),
  (13,0,36,36,0,36,1),
  (13,1,30,36,6,35,1),
  (13,0,33,37,0,37,1),
  (14,0,34,37,0,36,1),
  (13,1,31,37,5,35,1),
  (14,1,32,37,5,37,1),
  (13,0,35,38,0,38,1),
  (14,0,35,38,0,37,1),
  (13,1,31,38,5,35,1),
  (13,1,33,38,5,34,1),
  (13,1,30,37,5,36,1),
  (14,1,32,38,6,37,1)]

theorem part02_valid : part02.all valid = true := by
  simp only [part02, List.all_cons, List.all_nil, Bool.and_true, part02_v0,part02_v1,part02_v2,part02_v3,part02_v4,part02_v5,part02_v6,part02_v7,part02_v8,part02_v9,part02_v10,part02_v11,part02_v12,part02_v13,part02_v14]
#print axioms part02_valid
end Frankl78.Rank49
