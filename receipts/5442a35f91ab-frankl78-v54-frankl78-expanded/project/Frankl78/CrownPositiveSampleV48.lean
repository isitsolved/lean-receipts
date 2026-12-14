import Frankl78.CrownPositiveBridge

namespace Frankl78

/- The first concrete key of the original V26 list. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank_one_sample_v48 : RankOneCheckV26 ⟨32,0,13,32,0,32,18,18,14⟩ := by decide

#print axioms rank_one_sample_v48
end Frankl78
