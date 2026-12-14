import Frankl78.RankBridgeV49
namespace Frankl78.Rank49
open CrownDomain48
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem count_covered : covered.length = 174 := by decide +kernel
theorem count_remaining : remaining.length = 363 := by decide +kernel
theorem single_remaining : (remaining.filter (fun x => joint x == 1)).length = 23 := by decide +kernel
#print axioms count_remaining
#print axioms single_remaining
end Frankl78.Rank49
