import Frankl78.RankTestV49
import Frankl78.CrownDomainV48
namespace Frankl78.Rank49
open CrownDomain48
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def toRank (key : Key) : RankOneKeyV26 :=
  let (n,j,h,k,g,w,r) := key
  let a := h+j-n-r
  let b := w-n-r
  ⟨k,j,n,h,g,w,a,b,2*k-n-a-b-r⟩
def valid (key : Key) : Bool := joint key == 1 && check (toRank key)
end Frankl78.Rank49
