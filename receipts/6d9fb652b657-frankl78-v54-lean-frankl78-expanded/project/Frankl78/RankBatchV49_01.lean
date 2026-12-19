import Frankl78.RankKeysV49
namespace Frankl78.Rank49
open CrownDomain48
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part01_v0 : valid (13,0,32,33,0,32,1) = true := by decide +kernel
private theorem part01_v1 : valid (13,0,32,35,0,35,1) = true := by decide +kernel
private theorem part01_v2 : valid (13,1,30,35,5,35,1) = true := by decide +kernel
private theorem part01_v3 : valid (13,0,35,36,0,36,1) = true := by decide +kernel
private theorem part01_v4 : valid (13,1,30,36,6,34,1) = true := by decide +kernel
private theorem part01_v5 : valid (13,0,33,37,0,36,1) = true := by decide +kernel
private theorem part01_v6 : valid (14,0,34,37,0,35,1) = true := by decide +kernel
private theorem part01_v7 : valid (13,1,31,37,5,34,1) = true := by decide +kernel
private theorem part01_v8 : valid (14,1,32,37,5,36,1) = true := by decide +kernel
private theorem part01_v9 : valid (13,0,35,38,0,37,1) = true := by decide +kernel
private theorem part01_v10 : valid (14,0,35,38,0,36,1) = true := by decide +kernel
private theorem part01_v11 : valid (15,0,38,38,0,38,1) = true := by decide +kernel
private theorem part01_v12 : valid (13,1,32,38,6,38,1) = true := by decide +kernel
private theorem part01_v13 : valid (13,1,30,37,7,35,1) = true := by decide +kernel
private theorem part01_v14 : valid (14,1,32,38,5,36,1) = true := by decide +kernel

def part01 : List Key := [
  (13,0,32,33,0,32,1),
  (13,0,32,35,0,35,1),
  (13,1,30,35,5,35,1),
  (13,0,35,36,0,36,1),
  (13,1,30,36,6,34,1),
  (13,0,33,37,0,36,1),
  (14,0,34,37,0,35,1),
  (13,1,31,37,5,34,1),
  (14,1,32,37,5,36,1),
  (13,0,35,38,0,37,1),
  (14,0,35,38,0,36,1),
  (15,0,38,38,0,38,1),
  (13,1,32,38,6,38,1),
  (13,1,30,37,7,35,1),
  (14,1,32,38,5,36,1)]

theorem part01_valid : part01.all valid = true := by
  simp only [part01, List.all_cons, List.all_nil, Bool.and_true, part01_v0,part01_v1,part01_v2,part01_v3,part01_v4,part01_v5,part01_v6,part01_v7,part01_v8,part01_v9,part01_v10,part01_v11,part01_v12,part01_v13,part01_v14]
#print axioms part01_valid
end Frankl78.Rank49
