import FourRulesCore
import TripleRule
namespace H17Proof
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def fourS20 : FourNat := ![1,3,25,27]
def fourR20 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,4,1],![6,3,1,1],![6,1,1,4],![8,2,1,3]]
theorem fourLeaf20_0 : Solved (shape4 fourS20 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 25 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf20_1 : Solved (shape4 fourS20 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 25 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf20_2 : Solved (shape4 fourS20 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 27 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf20_3 : Solved (shape4 fourS20 ![1,4,4,1]) := by
  apply symmetry (k := 41) (q := [(1,4),(5,4),(41,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1026 _ (by decide +kernel)
theorem fourLeaf20_4 : Solved (shape4 fourS20 ![6,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(9,1),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW826 _ (by decide +kernel)
theorem fourLeaf20_5 : Solved (shape4 fourS20 ![6,1,1,4]) := by
  apply symmetry (k := 43) (q := [(1,1),(9,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW158 _ (by decide +kernel)
theorem fourLeaf20_6 : Solved (shape4 fourS20 ![8,2,1,3]) := by
  apply symmetry (k := 43) (q := [(1,2),(9,3),(43,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW407 _ (by decide +kernel)
theorem fourB20 : Solves4 fourS20 fourR20 := by
  unfold fourR20
  apply solves4_add fourLeaf20_0
  apply solves4_add fourLeaf20_1
  apply solves4_add fourLeaf20_2
  apply solves4_add fourLeaf20_3
  apply solves4_add fourLeaf20_4
  apply solves4_add fourLeaf20_5
  apply solves4_add fourLeaf20_6
  exact solves4_nil _
theorem fourTest20 : tested4 fourR20 := by unfold tested4; decide +kernel
def fourS21 : FourNat := ![1,3,25,29]
def fourR21 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,4,1],![6,3,1,1],![6,1,1,4],![8,2,1,3]]
theorem fourLeaf21_0 : Solved (shape4 fourS21 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 25 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf21_1 : Solved (shape4 fourS21 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 25 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf21_2 : Solved (shape4 fourS21 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 29 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf21_3 : Solved (shape4 fourS21 ![1,4,4,1]) := by
  apply symmetry (k := 41) (q := [(1,4),(5,4),(37,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1024 _ (by decide +kernel)
theorem fourLeaf21_4 : Solved (shape4 fourS21 ![6,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(33,1),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1007 _ (by decide +kernel)
theorem fourLeaf21_5 : Solved (shape4 fourS21 ![6,1,1,4]) := by
  apply symmetry (k := 43) (q := [(1,1),(33,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW322 _ (by decide +kernel)
theorem fourLeaf21_6 : Solved (shape4 fourS21 ![8,2,1,3]) := by
  apply symmetry (k := 43) (q := [(1,2),(33,3),(43,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW694 _ (by decide +kernel)
theorem fourB21 : Solves4 fourS21 fourR21 := by
  unfold fourR21
  apply solves4_add fourLeaf21_0
  apply solves4_add fourLeaf21_1
  apply solves4_add fourLeaf21_2
  apply solves4_add fourLeaf21_3
  apply solves4_add fourLeaf21_4
  apply solves4_add fourLeaf21_5
  apply solves4_add fourLeaf21_6
  exact solves4_nil _
theorem fourTest21 : tested4 fourR21 := by unfold tested4; decide +kernel
def fourS22 : FourNat := ![1,3,27,29]
def fourR22 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,4,1],![1,3,4,4],![6,1,3,1],![7,1,2,2],![8,1,1,1]]
theorem fourLeaf22_0 : Solved (shape4 fourS22 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 27 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf22_1 : Solved (shape4 fourS22 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 27 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf22_2 : Solved (shape4 fourS22 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 29 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf22_3 : Solved (shape4 fourS22 ![1,4,4,1]) := by
  apply symmetry (k := 43) (q := [(1,4),(9,4),(33,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1040 _ (by decide +kernel)
theorem fourLeaf22_4 : Solved (shape4 fourS22 ![1,3,4,4]) := by
  apply symmetry (k := 43) (q := [(1,3),(9,4),(33,4),(43,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW823 _ (by decide +kernel)
theorem fourLeaf22_5 : Solved (shape4 fourS22 ![6,1,3,1]) := by
  apply symmetry (k := 19) (q := [(1,3),(19,6),(57,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW952 _ (by decide +kernel)
theorem fourLeaf22_6 : Solved (shape4 fourS22 ![7,1,2,2]) := by
  apply symmetry (k := 19) (q := [(1,2),(19,7),(39,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW594 _ (by decide +kernel)
theorem fourLeaf22_7 : Solved (shape4 fourS22 ![8,1,1,1]) := by
  apply symmetry (k := 19) (q := [(1,1),(19,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW17 _ (by decide +kernel)
theorem fourB22 : Solves4 fourS22 fourR22 := by
  unfold fourR22
  apply solves4_add fourLeaf22_0
  apply solves4_add fourLeaf22_1
  apply solves4_add fourLeaf22_2
  apply solves4_add fourLeaf22_3
  apply solves4_add fourLeaf22_4
  apply solves4_add fourLeaf22_5
  apply solves4_add fourLeaf22_6
  apply solves4_add fourLeaf22_7
  exact solves4_nil _
theorem fourTest22 : tested4 fourR22 := by unfold tested4; decide +kernel
def fourS23 : FourNat := ![1,3,27,31]
def fourR23 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,1,4,4],![6,1,3,1],![7,1,2,1],![8,1,1,1]]
theorem fourLeaf23_0 : Solved (shape4 fourS23 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 27 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf23_1 : Solved (shape4 fourS23 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 27 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf23_2 : Solved (shape4 fourS23 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 31 1 27 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf23_3 : Solved (shape4 fourS23 ![1,1,4,4]) := by
  apply symmetry (k := 33) (q := [(1,4),(5,4),(29,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1021 _ (by decide +kernel)
theorem fourLeaf23_4 : Solved (shape4 fourS23 ![6,1,3,1]) := by
  apply symmetry (k := 19) (q := [(1,3),(19,6),(51,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW953 _ (by decide +kernel)
theorem fourLeaf23_5 : Solved (shape4 fourS23 ![7,1,2,1]) := by
  apply symmetry (k := 19) (q := [(1,2),(19,7),(51,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW595 _ (by decide +kernel)
theorem fourLeaf23_6 : Solved (shape4 fourS23 ![8,1,1,1]) := by
  apply symmetry (k := 19) (q := [(1,1),(19,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW17 _ (by decide +kernel)
theorem fourB23 : Solves4 fourS23 fourR23 := by
  unfold fourR23
  apply solves4_add fourLeaf23_0
  apply solves4_add fourLeaf23_1
  apply solves4_add fourLeaf23_2
  apply solves4_add fourLeaf23_3
  apply solves4_add fourLeaf23_4
  apply solves4_add fourLeaf23_5
  apply solves4_add fourLeaf23_6
  exact solves4_nil _
theorem fourTest23 : tested4 fourR23 := by unfold tested4; decide +kernel
def fourS24 : FourNat := ![1,3,29,31]
def fourR24 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,1,4,4],![1,4,3,4],![6,1,1,3],![8,3,1,2],![6,4,1,1]]
theorem fourLeaf24_0 : Solved (shape4 fourS24 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 29 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf24_1 : Solved (shape4 fourS24 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 29 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf24_2 : Solved (shape4 fourS24 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 31 1 29 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf24_3 : Solved (shape4 fourS24 ![1,1,4,4]) := by
  apply symmetry (k := 53) (q := [(1,4),(21,4),(31,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1059 _ (by decide +kernel)
theorem fourLeaf24_4 : Solved (shape4 fourS24 ![1,4,3,4]) := by
  apply symmetry (k := 53) (q := [(1,3),(21,4),(31,4),(53,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW961 _ (by decide +kernel)
theorem fourLeaf24_5 : Solved (shape4 fourS24 ![6,1,1,3]) := by
  apply symmetry (k := 33) (q := [(1,3),(29,1),(33,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW996 _ (by decide +kernel)
theorem fourLeaf24_6 : Solved (shape4 fourS24 ![8,3,1,2]) := by
  apply symmetry (k := 33) (q := [(1,2),(29,3),(33,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW665 _ (by decide +kernel)
theorem fourLeaf24_7 : Solved (shape4 fourS24 ![6,4,1,1]) := by
  apply symmetry (k := 33) (q := [(1,1),(29,4),(33,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW304 _ (by decide +kernel)
theorem fourB24 : Solves4 fourS24 fourR24 := by
  unfold fourR24
  apply solves4_add fourLeaf24_0
  apply solves4_add fourLeaf24_1
  apply solves4_add fourLeaf24_2
  apply solves4_add fourLeaf24_3
  apply solves4_add fourLeaf24_4
  apply solves4_add fourLeaf24_5
  apply solves4_add fourLeaf24_6
  apply solves4_add fourLeaf24_7
  exact solves4_nil _
theorem fourTest24 : tested4 fourR24 := by unfold tested4; decide +kernel
def fourS25 : FourNat := ![1,3,29,33]
def fourR25 : List FourNat := [![1,5,1,1],![1,1,5,1],![5,1,3,4],![1,4,2,3],![1,1,1,7],![1,1,2,6],![1,2,1,5],![2,3,2,4],![8,1,2,3],![1,4,1,4],![8,1,3,2],![6,1,4,1]]
theorem fourLeaf25_0 : Solved (shape4 fourS25 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 29 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf25_1 : Solved (shape4 fourS25 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 29 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf25_2 : Solved (shape4 fourS25 ![5,1,3,4]) := by
  apply symmetry (k := 31) (q := [(1,4),(3,3),(31,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1014 _ (by decide +kernel)
theorem fourLeaf25_3 : Solved (shape4 fourS25 ![1,4,2,3]) := by
  apply symmetry (k := 53) (q := [(1,2),(31,4),(43,3),(53,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW686 _ (by decide +kernel)
theorem fourLeaf25_4 : Solved (shape4 fourS25 ![1,1,1,7]) := by
  apply symmetry (k := 43) (q := [(1,1),(11,7),(33,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW175 _ (by decide +kernel)
theorem fourLeaf25_5 : Solved (shape4 fourS25 ![1,1,2,6]) := by
  apply symmetry (k := 43) (q := [(1,1),(11,6),(33,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW174 _ (by decide +kernel)
theorem fourLeaf25_6 : Solved (shape4 fourS25 ![1,2,1,5]) := by
  apply symmetry (k := 43) (q := [(1,2),(11,5),(43,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW448 _ (by decide +kernel)
theorem fourLeaf25_7 : Solved (shape4 fourS25 ![2,3,2,4]) := by
  apply symmetry (k := 53) (q := [(1,2),(31,3),(43,4),(53,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW680 _ (by decide +kernel)
theorem fourLeaf25_8 : Solved (shape4 fourS25 ![8,1,2,3]) := by
  apply symmetry (k := 31) (q := [(1,3),(3,2),(31,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW715 _ (by decide +kernel)
theorem fourLeaf25_9 : Solved (shape4 fourS25 ![1,4,1,4]) := by
  apply symmetry (k := 53) (q := [(1,1),(31,4),(43,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW317 _ (by decide +kernel)
theorem fourLeaf25_10 : Solved (shape4 fourS25 ![8,1,3,2]) := by
  apply symmetry (k := 31) (q := [(1,2),(3,3),(31,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW329 _ (by decide +kernel)
theorem fourLeaf25_11 : Solved (shape4 fourS25 ![6,1,4,1]) := by
  apply symmetry (k := 31) (q := [(1,1),(3,4),(31,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW133 _ (by decide +kernel)
theorem fourB25 : Solves4 fourS25 fourR25 := by
  unfold fourR25
  apply solves4_add fourLeaf25_0
  apply solves4_add fourLeaf25_1
  apply solves4_add fourLeaf25_2
  apply solves4_add fourLeaf25_3
  apply solves4_add fourLeaf25_4
  apply solves4_add fourLeaf25_5
  apply solves4_add fourLeaf25_6
  apply solves4_add fourLeaf25_7
  apply solves4_add fourLeaf25_8
  apply solves4_add fourLeaf25_9
  apply solves4_add fourLeaf25_10
  apply solves4_add fourLeaf25_11
  exact solves4_nil _
theorem fourTest25 : tested4 fourR25 := by unfold tested4; decide +kernel
def fourS26 : FourNat := ![1,3,31,33]
def fourR26 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,1,4],![6,3,1,1],![6,1,1,4],![8,2,1,3]]
theorem fourLeaf26_0 : Solved (shape4 fourS26 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 31 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf26_1 : Solved (shape4 fourS26 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 31 1 33 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf26_2 : Solved (shape4 fourS26 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 33 1 31 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf26_3 : Solved (shape4 fourS26 ![1,4,1,4]) := by
  apply symmetry (k := 43) (q := [(1,4),(11,4),(43,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1048 _ (by decide +kernel)
theorem fourLeaf26_4 : Solved (shape4 fourS26 ![6,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(11,1),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW858 _ (by decide +kernel)
theorem fourLeaf26_5 : Solved (shape4 fourS26 ![6,1,1,4]) := by
  apply symmetry (k := 43) (q := [(1,1),(11,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW169 _ (by decide +kernel)
theorem fourLeaf26_6 : Solved (shape4 fourS26 ![8,2,1,3]) := by
  apply symmetry (k := 43) (q := [(1,2),(11,3),(43,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW429 _ (by decide +kernel)
theorem fourB26 : Solves4 fourS26 fourR26 := by
  unfold fourR26
  apply solves4_add fourLeaf26_0
  apply solves4_add fourLeaf26_1
  apply solves4_add fourLeaf26_2
  apply solves4_add fourLeaf26_3
  apply solves4_add fourLeaf26_4
  apply solves4_add fourLeaf26_5
  apply solves4_add fourLeaf26_6
  exact solves4_nil _
theorem fourTest26 : tested4 fourR26 := by unfold tested4; decide +kernel
def fourS27 : FourNat := ![1,3,31,35]
def fourR27 : List FourNat := [![1,5,1,1],![1,1,1,5],![5,3,1,1],![6,1,1,4],![6,2,1,3],![7,1,1,2],![7,2,1,1],![8,1,1,1]]
theorem fourLeaf27_0 : Solved (shape4 fourS27 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 31 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf27_1 : Solved (shape4 fourS27 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 35 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf27_2 : Solved (shape4 fourS27 ![5,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(31,1),(43,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1003 _ (by decide +kernel)
theorem fourLeaf27_3 : Solved (shape4 fourS27 ![6,1,1,4]) := by
  apply symmetry (k := 43) (q := [(1,1),(31,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW319 _ (by decide +kernel)
theorem fourLeaf27_4 : Solved (shape4 fourS27 ![6,2,1,3]) := by
  apply symmetry (k := 43) (q := [(1,2),(31,3),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW682 _ (by decide +kernel)
theorem fourLeaf27_5 : Solved (shape4 fourS27 ![7,1,1,2]) := by
  apply symmetry (k := 43) (q := [(1,1),(31,2),(43,7)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW311 _ (by decide +kernel)
theorem fourLeaf27_6 : Solved (shape4 fourS27 ![7,2,1,1]) := by
  apply symmetry (k := 11) (q := [(1,1),(11,7),(33,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW176 _ (by decide +kernel)
theorem fourLeaf27_7 : Solved (shape4 fourS27 ![8,1,1,1]) := by
  apply symmetry (k := 11) (q := [(1,1),(11,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW16 _ (by decide +kernel)
theorem fourB27 : Solves4 fourS27 fourR27 := by
  unfold fourR27
  apply solves4_add fourLeaf27_0
  apply solves4_add fourLeaf27_1
  apply solves4_add fourLeaf27_2
  apply solves4_add fourLeaf27_3
  apply solves4_add fourLeaf27_4
  apply solves4_add fourLeaf27_5
  apply solves4_add fourLeaf27_6
  apply solves4_add fourLeaf27_7
  exact solves4_nil _
theorem fourTest27 : tested4 fourR27 := by unfold tested4; decide +kernel
def fourS28 : FourNat := ![1,3,33,35]
def fourR28 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,4,1],![1,3,4,4],![6,1,3,1],![7,1,2,1],![8,1,1,1]]
theorem fourLeaf28_0 : Solved (shape4 fourS28 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 33 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf28_1 : Solved (shape4 fourS28 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 33 1 35 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf28_2 : Solved (shape4 fourS28 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 35 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf28_3 : Solved (shape4 fourS28 ![1,4,4,1]) := by
  apply symmetry (k := 43) (q := [(1,4),(11,4),(31,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1047 _ (by decide +kernel)
theorem fourLeaf28_4 : Solved (shape4 fourS28 ![1,3,4,4]) := by
  apply symmetry (k := 43) (q := [(1,3),(11,4),(31,4),(43,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW854 _ (by decide +kernel)
theorem fourLeaf28_5 : Solved (shape4 fourS28 ![6,1,3,1]) := by
  apply symmetry (k := 31) (q := [(1,3),(31,6),(35,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1006 _ (by decide +kernel)
theorem fourLeaf28_6 : Solved (shape4 fourS28 ![7,1,2,1]) := by
  apply symmetry (k := 31) (q := [(1,2),(31,7),(35,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW692 _ (by decide +kernel)
theorem fourLeaf28_7 : Solved (shape4 fourS28 ![8,1,1,1]) := by
  apply symmetry (k := 31) (q := [(1,1),(31,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW321 _ (by decide +kernel)
theorem fourB28 : Solves4 fourS28 fourR28 := by
  unfold fourR28
  apply solves4_add fourLeaf28_0
  apply solves4_add fourLeaf28_1
  apply solves4_add fourLeaf28_2
  apply solves4_add fourLeaf28_3
  apply solves4_add fourLeaf28_4
  apply solves4_add fourLeaf28_5
  apply solves4_add fourLeaf28_6
  apply solves4_add fourLeaf28_7
  exact solves4_nil _
theorem fourTest28 : tested4 fourR28 := by unfold tested4; decide +kernel
def fourS29 : FourNat := ![1,3,33,37]
def fourR29 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,1,4,4],![6,1,3,1],![6,1,1,4],![8,1,2,3]]
theorem fourLeaf29_0 : Solved (shape4 fourS29 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 33 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf29_1 : Solved (shape4 fourS29 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 33 1 37 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf29_2 : Solved (shape4 fourS29 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 37 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf29_3 : Solved (shape4 fourS29 ![1,1,4,4]) := by
  apply symmetry (k := 31) (q := [(1,4),(5,4),(31,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1022 _ (by decide +kernel)
theorem fourLeaf29_4 : Solved (shape4 fourS29 ![6,1,3,1]) := by
  apply symmetry (k := 31) (q := [(1,3),(5,1),(31,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW764 _ (by decide +kernel)
theorem fourLeaf29_5 : Solved (shape4 fourS29 ![6,1,1,4]) := by
  apply symmetry (k := 31) (q := [(1,1),(5,4),(31,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW140 _ (by decide +kernel)
theorem fourLeaf29_6 : Solved (shape4 fourS29 ![8,1,2,3]) := by
  apply symmetry (k := 31) (q := [(1,2),(5,3),(31,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW352 _ (by decide +kernel)
theorem fourB29 : Solves4 fourS29 fourR29 := by
  unfold fourR29
  apply solves4_add fourLeaf29_0
  apply solves4_add fourLeaf29_1
  apply solves4_add fourLeaf29_2
  apply solves4_add fourLeaf29_3
  apply solves4_add fourLeaf29_4
  apply solves4_add fourLeaf29_5
  apply solves4_add fourLeaf29_6
  exact solves4_nil _
theorem fourTest29 : tested4 fourR29 := by unfold tested4; decide +kernel
end H17Proof
