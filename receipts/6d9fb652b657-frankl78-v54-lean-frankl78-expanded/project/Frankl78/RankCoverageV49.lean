import Frankl78.RankBatchV49_00
import Frankl78.RankBatchV49_01
import Frankl78.RankBatchV49_02
import Frankl78.RankBatchV49_03
import Frankl78.RankBatchV49_04
import Frankl78.RankBatchV49_05
import Frankl78.RankBatchV49_06
import Frankl78.RankBatchV49_07
import Frankl78.RankBatchV49_08
import Frankl78.RankBatchV49_09
import Frankl78.RankBatchV49_10
import Frankl78.RankBatchV49_11
namespace Frankl78.Rank49
open CrownDomain48
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def covered : List Key :=
  part00 ++ part01 ++ part02 ++ part03 ++ part04 ++ part05 ++ part06 ++ part07 ++ part08 ++ part09 ++ part10 ++ part11
theorem covered_valid : covered.all valid = true := by
  simp only [covered,List.all_append,Bool.and_true,part00_valid,part01_valid,part02_valid,part03_valid,part04_valid,part05_valid,part06_valid,part07_valid,part08_valid,part09_valid,part10_valid,part11_valid]
end Frankl78.Rank49
