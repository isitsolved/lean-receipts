import Frankl78.RankKeysV49
namespace Frankl78.Rank49
open CrownDomain48
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part00_v0 : valid (13,0,32,32,0,32,1) = true := by decide +kernel
private theorem part00_v1 : valid (13,0,32,35,0,34,1) = true := by decide +kernel
private theorem part00_v2 : valid (13,1,30,35,5,34,1) = true := by decide +kernel
private theorem part00_v3 : valid (13,0,35,36,0,35,1) = true := by decide +kernel
private theorem part00_v4 : valid (13,1,30,36,5,36,1) = true := by decide +kernel
private theorem part00_v5 : valid (13,0,33,37,0,35,1) = true := by decide +kernel
private theorem part00_v6 : valid (13,0,37,37,0,37,1) = true := by decide +kernel
private theorem part00_v7 : valid (13,1,30,37,5,35,1) = true := by decide +kernel
private theorem part00_v8 : valid (13,1,32,37,5,37,1) = true := by decide +kernel
private theorem part00_v9 : valid (13,0,35,38,0,36,1) = true := by decide +kernel
private theorem part00_v10 : valid (14,0,35,38,0,35,1) = true := by decide +kernel
private theorem part00_v11 : valid (15,0,37,38,0,38,1) = true := by decide +kernel
private theorem part00_v12 : valid (13,1,32,38,6,37,1) = true := by decide +kernel
private theorem part00_v13 : valid (13,1,30,37,6,35,1) = true := by decide +kernel
private theorem part00_v14 : valid (13,1,31,38,6,38,1) = true := by decide +kernel

def part00 : List Key := [
  (13,0,32,32,0,32,1),
  (13,0,32,35,0,34,1),
  (13,1,30,35,5,34,1),
  (13,0,35,36,0,35,1),
  (13,1,30,36,5,36,1),
  (13,0,33,37,0,35,1),
  (13,0,37,37,0,37,1),
  (13,1,30,37,5,35,1),
  (13,1,32,37,5,37,1),
  (13,0,35,38,0,36,1),
  (14,0,35,38,0,35,1),
  (15,0,37,38,0,38,1),
  (13,1,32,38,6,37,1),
  (13,1,30,37,6,35,1),
  (13,1,31,38,6,38,1)]

theorem part00_valid : part00.all valid = true := by
  simp only [part00, List.all_cons, List.all_nil, Bool.and_true, part00_v0,part00_v1,part00_v2,part00_v3,part00_v4,part00_v5,part00_v6,part00_v7,part00_v8,part00_v9,part00_v10,part00_v11,part00_v12,part00_v13,part00_v14]
#print axioms part00_valid
end Frankl78.Rank49
