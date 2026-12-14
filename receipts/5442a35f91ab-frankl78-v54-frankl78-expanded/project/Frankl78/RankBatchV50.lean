import Frankl78.RankTestV50
namespace Frankl78.Rank50
open CrownDomain48 Rank49
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem v0 : valid (13,1,30,37,6,37,1) = true := by decide +kernel
private theorem v1 : valid (13,1,30,37,7,36,1) = true := by decide +kernel
private theorem v2 : valid (13,1,30,37,7,37,1) = true := by decide +kernel
private theorem v3 : valid (13,0,32,38,0,37,1) = true := by decide +kernel
private theorem v4 : valid (13,0,32,38,0,38,1) = true := by decide +kernel
private theorem v5 : valid (15,0,36,38,0,36,1) = true := by decide +kernel
private theorem v6 : valid (15,0,36,38,0,37,1) = true := by decide +kernel
private theorem v7 : valid (13,1,30,38,5,36,1) = true := by decide +kernel
private theorem v8 : valid (13,1,30,38,5,37,1) = true := by decide +kernel
private theorem v9 : valid (13,1,30,38,5,38,1) = true := by decide +kernel
private theorem v10 : valid (13,1,30,38,6,36,1) = true := by decide +kernel
private theorem v11 : valid (13,1,30,38,6,37,1) = true := by decide +kernel
private theorem v12 : valid (13,1,30,38,6,38,1) = true := by decide +kernel
private theorem v13 : valid (13,1,30,38,7,36,1) = true := by decide +kernel
private theorem v14 : valid (13,1,30,38,7,37,1) = true := by decide +kernel
private theorem v15 : valid (13,1,30,38,7,38,1) = true := by decide +kernel
private theorem v16 : valid (13,1,30,38,8,36,1) = true := by decide +kernel
private theorem v17 : valid (13,1,30,38,8,37,1) = true := by decide +kernel
private theorem v18 : valid (13,1,30,38,8,38,1) = true := by decide +kernel
private theorem v19 : valid (13,1,31,38,7,37,1) = true := by decide +kernel
private theorem v20 : valid (13,1,31,38,7,38,1) = true := by decide +kernel
private theorem v21 : valid (14,1,32,38,6,36,1) = true := by decide +kernel

private theorem v22 : valid (16,0,38,38,0,38,1) = true := by decide +kernel

def covered : List Key := [
  (13,1,30,37,6,37,1),
  (13,1,30,37,7,36,1),
  (13,1,30,37,7,37,1),
  (13,0,32,38,0,37,1),
  (13,0,32,38,0,38,1),
  (15,0,36,38,0,36,1),
  (15,0,36,38,0,37,1),
  (13,1,30,38,5,36,1),
  (13,1,30,38,5,37,1),
  (13,1,30,38,5,38,1),
  (13,1,30,38,6,36,1),
  (13,1,30,38,6,37,1),
  (13,1,30,38,6,38,1),
  (13,1,30,38,7,36,1),
  (13,1,30,38,7,37,1),
  (13,1,30,38,7,38,1),
  (13,1,30,38,8,36,1),
  (13,1,30,38,8,37,1),
  (13,1,30,38,8,38,1),
  (13,1,31,38,7,37,1),
  (13,1,31,38,7,38,1),
  (14,1,32,38,6,36,1),
  (16,0,38,38,0,38,1)]

theorem covered_valid : covered.all valid = true := by
  simp only [covered, List.all_cons, List.all_nil, Bool.and_true, v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22]
#print axioms covered_valid
end Frankl78.Rank50
