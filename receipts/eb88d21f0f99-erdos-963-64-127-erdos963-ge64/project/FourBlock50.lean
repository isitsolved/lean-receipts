import FourRulesCore
import TripleRule
namespace H17Proof
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def fourS50 : FourNat := ![1,3,55,57]
def fourR50 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![5,1,4,4],![6,1,3,1],![7,1,2,2],![8,1,1,1]]
theorem fourLeaf50_0 : Solved (shape4 fourS50 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 55 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf50_1 : Solved (shape4 fourS50 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 55 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf50_2 : Solved (shape4 fourS50 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 57 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf50_3 : Solved (shape4 fourS50 ![5,1,4,4]) := by
  apply symmetry (k := 7) (q := [(1,4),(7,5),(15,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1038 _ (by decide +kernel)
theorem fourLeaf50_4 : Solved (shape4 fourS50 ![6,1,3,1]) := by
  apply symmetry (k := 7) (q := [(1,3),(7,6),(21,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW808 _ (by decide +kernel)
theorem fourLeaf50_5 : Solved (shape4 fourS50 ![7,1,2,2]) := by
  apply symmetry (k := 7) (q := [(1,2),(7,7),(15,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW400 _ (by decide +kernel)
theorem fourLeaf50_6 : Solved (shape4 fourS50 ![8,1,1,1]) := by
  apply symmetry (k := 7) (q := [(1,1),(7,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW155 _ (by decide +kernel)
theorem fourB50 : Solves4 fourS50 fourR50 := by
  unfold fourR50
  apply solves4_add fourLeaf50_0
  apply solves4_add fourLeaf50_1
  apply solves4_add fourLeaf50_2
  apply solves4_add fourLeaf50_3
  apply solves4_add fourLeaf50_4
  apply solves4_add fourLeaf50_5
  apply solves4_add fourLeaf50_6
  exact solves4_nil _
theorem fourTest50 : tested4 fourR50 := by unfold tested4; decide +kernel
def fourS51 : FourNat := ![1,3,55,59]
def fourR51 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![5,1,4,1],![6,1,3,1],![7,1,2,1],![8,1,1,1]]
theorem fourLeaf51_0 : Solved (shape4 fourS51 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 55 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf51_1 : Solved (shape4 fourS51 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 55 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf51_2 : Solved (shape4 fourS51 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 59 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf51_3 : Solved (shape4 fourS51 ![5,1,4,1]) := by
  apply symmetry (k := 7) (q := [(1,4),(7,5),(21,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1039 _ (by decide +kernel)
theorem fourLeaf51_4 : Solved (shape4 fourS51 ![6,1,3,1]) := by
  apply symmetry (k := 7) (q := [(1,3),(7,6),(21,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW808 _ (by decide +kernel)
theorem fourLeaf51_5 : Solved (shape4 fourS51 ![7,1,2,1]) := by
  apply symmetry (k := 7) (q := [(1,2),(7,7),(21,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW401 _ (by decide +kernel)
theorem fourLeaf51_6 : Solved (shape4 fourS51 ![8,1,1,1]) := by
  apply symmetry (k := 7) (q := [(1,1),(7,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW155 _ (by decide +kernel)
theorem fourB51 : Solves4 fourS51 fourR51 := by
  unfold fourR51
  apply solves4_add fourLeaf51_0
  apply solves4_add fourLeaf51_1
  apply solves4_add fourLeaf51_2
  apply solves4_add fourLeaf51_3
  apply solves4_add fourLeaf51_4
  apply solves4_add fourLeaf51_5
  apply solves4_add fourLeaf51_6
  exact solves4_nil _
theorem fourTest51 : tested4 fourR51 := by unfold tested4; decide +kernel
def fourS52 : FourNat := ![1,3,57,59]
def fourR52 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![5,1,4,4],![6,1,3,1],![7,1,2,2],![8,1,1,1]]
theorem fourLeaf52_0 : Solved (shape4 fourS52 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 57 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf52_1 : Solved (shape4 fourS52 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 57 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf52_2 : Solved (shape4 fourS52 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 59 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf52_3 : Solved (shape4 fourS52 ![5,1,4,4]) := by
  apply symmetry (k := 9) (q := [(1,4),(9,5),(19,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1043 _ (by decide +kernel)
theorem fourLeaf52_4 : Solved (shape4 fourS52 ![6,1,3,1]) := by
  apply symmetry (k := 9) (q := [(1,3),(9,6),(27,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW829 _ (by decide +kernel)
theorem fourLeaf52_5 : Solved (shape4 fourS52 ![7,1,2,2]) := by
  apply symmetry (k := 9) (q := [(1,2),(9,7),(19,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW416 _ (by decide +kernel)
theorem fourLeaf52_6 : Solved (shape4 fourS52 ![8,1,1,1]) := by
  apply symmetry (k := 9) (q := [(1,1),(9,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW160 _ (by decide +kernel)
theorem fourB52 : Solves4 fourS52 fourR52 := by
  unfold fourR52
  apply solves4_add fourLeaf52_0
  apply solves4_add fourLeaf52_1
  apply solves4_add fourLeaf52_2
  apply solves4_add fourLeaf52_3
  apply solves4_add fourLeaf52_4
  apply solves4_add fourLeaf52_5
  apply solves4_add fourLeaf52_6
  exact solves4_nil _
theorem fourTest52 : tested4 fourR52 := by unfold tested4; decide +kernel
def fourS53 : FourNat := ![1,3,57,61]
def fourR53 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![5,1,4,1],![6,1,3,1],![7,1,2,1],![8,1,1,1]]
theorem fourLeaf53_0 : Solved (shape4 fourS53 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 57 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf53_1 : Solved (shape4 fourS53 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 57 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf53_2 : Solved (shape4 fourS53 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 61 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf53_3 : Solved (shape4 fourS53 ![5,1,4,1]) := by
  apply symmetry (k := 9) (q := [(1,4),(9,5),(27,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1044 _ (by decide +kernel)
theorem fourLeaf53_4 : Solved (shape4 fourS53 ![6,1,3,1]) := by
  apply symmetry (k := 9) (q := [(1,3),(9,6),(27,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW829 _ (by decide +kernel)
theorem fourLeaf53_5 : Solved (shape4 fourS53 ![7,1,2,1]) := by
  apply symmetry (k := 9) (q := [(1,2),(9,7),(27,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW417 _ (by decide +kernel)
theorem fourLeaf53_6 : Solved (shape4 fourS53 ![8,1,1,1]) := by
  apply symmetry (k := 9) (q := [(1,1),(9,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW160 _ (by decide +kernel)
theorem fourB53 : Solves4 fourS53 fourR53 := by
  unfold fourR53
  apply solves4_add fourLeaf53_0
  apply solves4_add fourLeaf53_1
  apply solves4_add fourLeaf53_2
  apply solves4_add fourLeaf53_3
  apply solves4_add fourLeaf53_4
  apply solves4_add fourLeaf53_5
  apply solves4_add fourLeaf53_6
  exact solves4_nil _
theorem fourTest53 : tested4 fourR53 := by unfold tested4; decide +kernel
def fourS54 : FourNat := ![1,3,59,61]
def fourR54 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![5,1,4,4],![6,1,3,1],![7,1,2,2],![8,1,1,1]]
theorem fourLeaf54_0 : Solved (shape4 fourS54 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 59 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf54_1 : Solved (shape4 fourS54 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 59 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf54_2 : Solved (shape4 fourS54 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 61 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf54_3 : Solved (shape4 fourS54 ![5,1,4,4]) := by
  apply symmetry (k := 13) (q := [(1,4),(13,5),(25,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1053 _ (by decide +kernel)
theorem fourLeaf54_4 : Solved (shape4 fourS54 ![6,1,3,1]) := by
  apply symmetry (k := 13) (q := [(1,3),(13,6),(39,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW894 _ (by decide +kernel)
theorem fourLeaf54_5 : Solved (shape4 fourS54 ![7,1,2,2]) := by
  apply symmetry (k := 13) (q := [(1,2),(13,7),(25,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW490 _ (by decide +kernel)
theorem fourLeaf54_6 : Solved (shape4 fourS54 ![8,1,1,1]) := by
  apply symmetry (k := 13) (q := [(1,1),(13,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW197 _ (by decide +kernel)
theorem fourB54 : Solves4 fourS54 fourR54 := by
  unfold fourR54
  apply solves4_add fourLeaf54_0
  apply solves4_add fourLeaf54_1
  apply solves4_add fourLeaf54_2
  apply solves4_add fourLeaf54_3
  apply solves4_add fourLeaf54_4
  apply solves4_add fourLeaf54_5
  apply solves4_add fourLeaf54_6
  exact solves4_nil _
theorem fourTest54 : tested4 fourR54 := by unfold tested4; decide +kernel
def fourS55 : FourNat := ![1,3,59,63]
def fourR55 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,1,4,4],![6,1,3,1],![7,1,2,1],![8,1,1,1]]
theorem fourLeaf55_0 : Solved (shape4 fourS55 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 59 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf55_1 : Solved (shape4 fourS55 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 59 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf55_2 : Solved (shape4 fourS55 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 63 1 59 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf55_3 : Solved (shape4 fourS55 ![1,1,4,4]) := by
  apply symmetry (k := 63) (q := [(1,4),(5,4),(61,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1029 _ (by decide +kernel)
theorem fourLeaf55_4 : Solved (shape4 fourS55 ![6,1,3,1]) := by
  apply symmetry (k := 13) (q := [(1,3),(13,6),(39,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW894 _ (by decide +kernel)
theorem fourLeaf55_5 : Solved (shape4 fourS55 ![7,1,2,1]) := by
  apply symmetry (k := 13) (q := [(1,2),(13,7),(39,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW492 _ (by decide +kernel)
theorem fourLeaf55_6 : Solved (shape4 fourS55 ![8,1,1,1]) := by
  apply symmetry (k := 13) (q := [(1,1),(13,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW197 _ (by decide +kernel)
theorem fourB55 : Solves4 fourS55 fourR55 := by
  unfold fourR55
  apply solves4_add fourLeaf55_0
  apply solves4_add fourLeaf55_1
  apply solves4_add fourLeaf55_2
  apply solves4_add fourLeaf55_3
  apply solves4_add fourLeaf55_4
  apply solves4_add fourLeaf55_5
  apply solves4_add fourLeaf55_6
  exact solves4_nil _
theorem fourTest55 : tested4 fourR55 := by unfold tested4; decide +kernel
def fourS56 : FourNat := ![1,3,61,63]
def fourR56 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,3,1,5],![1,4,4,4],![1,1,2,6],![5,2,3,5],![6,3,1,1],![1,1,4,5],![7,1,1,3]]
theorem fourLeaf56_0 : Solved (shape4 fourS56 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 61 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf56_1 : Solved (shape4 fourS56 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 61 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf56_2 : Solved (shape4 fourS56 ![1,3,1,5]) := by
  apply symmetry (k := 43) (q := [(1,3),(21,5),(63,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW966 _ (by decide +kernel)
theorem fourLeaf56_3 : Solved (shape4 fourS56 ![1,4,4,4]) := by
  apply symmetry (k := 63) (q := [(1,4),(3,4),(61,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1018 _ (by decide +kernel)
theorem fourLeaf56_4 : Solved (shape4 fourS56 ![1,1,2,6]) := by
  apply symmetry (k := 43) (q := [(1,1),(21,6),(63,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW269 _ (by decide +kernel)
theorem fourLeaf56_5 : Solved (shape4 fourS56 ![5,2,3,5]) := by
  apply symmetry (k := 43) (q := [(1,2),(21,5),(43,5),(63,3)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW612 _ (by decide +kernel)
theorem fourLeaf56_6 : Solved (shape4 fourS56 ![6,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(21,1),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW962 _ (by decide +kernel)
theorem fourLeaf56_7 : Solved (shape4 fourS56 ![1,1,4,5]) := by
  apply symmetry (k := 43) (q := [(1,1),(21,5),(63,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW267 _ (by decide +kernel)
theorem fourLeaf56_8 : Solved (shape4 fourS56 ![7,1,1,3]) := by
  apply symmetry (k := 21) (q := [(1,1),(21,7),(43,3)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW271 _ (by decide +kernel)
theorem fourB56 : Solves4 fourS56 fourR56 := by
  unfold fourR56
  apply solves4_add fourLeaf56_0
  apply solves4_add fourLeaf56_1
  apply solves4_add fourLeaf56_2
  apply solves4_add fourLeaf56_3
  apply solves4_add fourLeaf56_4
  apply solves4_add fourLeaf56_5
  apply solves4_add fourLeaf56_6
  apply solves4_add fourLeaf56_7
  apply solves4_add fourLeaf56_8
  exact solves4_nil _
theorem fourTest56 : tested4 fourR56 := by unfold tested4; decide +kernel
def fourS57 : FourNat := ![1,5,7,9]
def fourR57 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,3],![1,4,3,2],![1,2,4,1]]
theorem fourLeaf57_0 : Solved (shape4 fourS57 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 5 1 7 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf57_1 : Solved (shape4 fourS57 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 7 1 5 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf57_2 : Solved (shape4 fourS57 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 9 1 5 7 (by decide +kernel))
  decide +kernel
theorem fourLeaf57_3 : Solved (shape4 fourS57 ![1,4,3,2]) := by
  apply symmetry (k := 57) (q := [(1,2),(15,3),(29,4),(57,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW502 _ (by decide +kernel)
theorem fourLeaf57_4 : Solved (shape4 fourS57 ![1,2,4,1]) := by
  apply symmetry (k := 57) (q := [(1,1),(15,4),(29,2),(57,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW209 _ (by decide +kernel)
theorem fourB57 : Solves4 fourS57 fourR57 := by
  unfold fourR57
  apply solves4_add fourLeaf57_0
  apply solves4_add fourLeaf57_1
  apply solves4_add fourLeaf57_2
  apply solves4_add fourLeaf57_3
  apply solves4_add fourLeaf57_4
  exact solves4_nil _
theorem fourTest57 : tested4 fourR57 := by unfold tested4; decide +kernel
def fourS58 : FourNat := ![1,7,9,11]
def fourR58 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,3],![8,3,1,2],![6,4,1,1]]
theorem fourLeaf58_0 : Solved (shape4 fourS58 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 7 1 9 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf58_1 : Solved (shape4 fourS58 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 9 1 7 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf58_2 : Solved (shape4 fourS58 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 11 1 7 9 (by decide +kernel))
  decide +kernel
theorem fourLeaf58_3 : Solved (shape4 fourS58 ![8,3,1,2]) := by
  apply symmetry (k := 35) (q := [(1,2),(11,3),(35,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW427 _ (by decide +kernel)
theorem fourLeaf58_4 : Solved (shape4 fourS58 ![6,4,1,1]) := by
  apply symmetry (k := 35) (q := [(1,1),(11,4),(35,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW167 _ (by decide +kernel)
theorem fourB58 : Solves4 fourS58 fourR58 := by
  unfold fourR58
  apply solves4_add fourLeaf58_0
  apply solves4_add fourLeaf58_1
  apply solves4_add fourLeaf58_2
  apply solves4_add fourLeaf58_3
  apply solves4_add fourLeaf58_4
  exact solves4_nil _
theorem fourTest58 : tested4 fourR58 := by unfold tested4; decide +kernel
def fourS59 : FourNat := ![1,9,11,13]
def fourR59 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf59_0 : Solved (shape4 fourS59 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 9 1 11 13 (by decide +kernel))
  decide +kernel
theorem fourLeaf59_1 : Solved (shape4 fourS59 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 11 1 9 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf59_2 : Solved (shape4 fourS59 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 13 1 9 11 (by decide +kernel))
  decide +kernel
theorem fourB59 : Solves4 fourS59 fourR59 := by
  unfold fourR59
  apply solves4_add fourLeaf59_0
  apply solves4_add fourLeaf59_1
  apply solves4_add fourLeaf59_2
  exact solves4_nil _
theorem fourTest59 : tested4 fourR59 := by unfold tested4; decide +kernel
end H17Proof
