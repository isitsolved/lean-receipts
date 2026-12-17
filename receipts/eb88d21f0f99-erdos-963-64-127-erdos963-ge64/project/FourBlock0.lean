import FourRulesCore
import TripleRule
namespace H17Proof
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def fourS0 : FourNat := ![1,3,5,7]
def fourR0 : List FourNat := [![1,1,5,1],![1,1,1,5],![1,1,4,4],![1,5,1,3],![3,5,4,1],![2,3,4,3],![3,4,4,2],![8,2,3,4],![8,2,4,3],![4,3,2,4],![3,3,3,3],![4,3,4,2],![1,4,1,4],![8,4,2,3],![5,4,3,2],![5,4,4,1],![1,5,2,2],![6,5,3,1],![1,6,1,1]]
theorem fourLeaf0_0 : Solved (shape4 fourS0 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 5 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf0_1 : Solved (shape4 fourS0 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 7 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf0_2 : Solved (shape4 fourS0 ![1,1,4,4]) := by
  apply symmetry (k := 55) (q := [(1,4),(19,4),(55,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1058 _ (by decide +kernel)
theorem fourLeaf0_3 : Solved (shape4 fourS0 ![1,5,1,3]) := by
  apply symmetry (k := 55) (q := [(1,3),(19,1),(37,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW934 _ (by decide +kernel)
theorem fourLeaf0_4 : Solved (shape4 fourS0 ![3,5,4,1]) := by
  apply symmetry (k := 55) (q := [(1,1),(19,4),(37,5),(55,3)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW254 _ (by decide +kernel)
theorem fourLeaf0_5 : Solved (shape4 fourS0 ![2,3,4,3]) := by
  apply symmetry (k := 55) (q := [(1,3),(19,4),(37,3),(55,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW947 _ (by decide +kernel)
theorem fourLeaf0_6 : Solved (shape4 fourS0 ![3,4,4,2]) := by
  apply symmetry (k := 55) (q := [(1,2),(19,4),(37,4),(55,3)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW582 _ (by decide +kernel)
theorem fourLeaf0_7 : Solved (shape4 fourS0 ![8,2,3,4]) := by
  apply symmetry (k := 43) (q := [(1,2),(41,3),(43,8),(45,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW709 _ (by decide +kernel)
theorem fourLeaf0_8 : Solved (shape4 fourS0 ![8,2,4,3]) := by
  apply symmetry (k := 43) (q := [(1,2),(41,4),(43,8),(45,3)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW711 _ (by decide +kernel)
theorem fourLeaf0_9 : Solved (shape4 fourS0 ![4,3,2,4]) := by
  apply symmetry (k := 51) (q := [(1,2),(25,3),(27,4),(51,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW634 _ (by decide +kernel)
theorem fourLeaf0_10 : Solved (shape4 fourS0 ![3,3,3,3]) := by
  apply symmetry (k := 55) (q := [(1,3),(19,3),(37,3),(55,3)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW932 _ (by decide +kernel)
theorem fourLeaf0_11 : Solved (shape4 fourS0 ![4,3,4,2]) := by
  apply symmetry (k := 55) (q := [(1,2),(19,4),(37,3),(55,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW581 _ (by decide +kernel)
theorem fourLeaf0_12 : Solved (shape4 fourS0 ![1,4,1,4]) := by
  apply symmetry (k := 51) (q := [(1,1),(25,4),(27,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW278 _ (by decide +kernel)
theorem fourLeaf0_13 : Solved (shape4 fourS0 ![8,4,2,3]) := by
  apply symmetry (k := 51) (q := [(1,2),(25,4),(27,3),(51,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW637 _ (by decide +kernel)
theorem fourLeaf0_14 : Solved (shape4 fourS0 ![5,4,3,2]) := by
  apply symmetry (k := 55) (q := [(1,2),(19,3),(37,4),(55,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW564 _ (by decide +kernel)
theorem fourLeaf0_15 : Solved (shape4 fourS0 ![5,4,4,1]) := by
  apply symmetry (k := 55) (q := [(1,1),(19,4),(37,4),(55,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW253 _ (by decide +kernel)
theorem fourLeaf0_16 : Solved (shape4 fourS0 ![1,5,2,2]) := by
  apply symmetry (k := 55) (q := [(1,2),(19,2),(37,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW552 _ (by decide +kernel)
theorem fourLeaf0_17 : Solved (shape4 fourS0 ![6,5,3,1]) := by
  apply symmetry (k := 55) (q := [(1,1),(19,3),(37,5),(55,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW240 _ (by decide +kernel)
theorem fourLeaf0_18 : Solved (shape4 fourS0 ![1,6,1,1]) := by
  apply symmetry (k := 51) (q := [(1,1),(25,6),(27,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW284 _ (by decide +kernel)
theorem fourB0 : Solves4 fourS0 fourR0 := by
  unfold fourR0
  apply solves4_add fourLeaf0_0
  apply solves4_add fourLeaf0_1
  apply solves4_add fourLeaf0_2
  apply solves4_add fourLeaf0_3
  apply solves4_add fourLeaf0_4
  apply solves4_add fourLeaf0_5
  apply solves4_add fourLeaf0_6
  apply solves4_add fourLeaf0_7
  apply solves4_add fourLeaf0_8
  apply solves4_add fourLeaf0_9
  apply solves4_add fourLeaf0_10
  apply solves4_add fourLeaf0_11
  apply solves4_add fourLeaf0_12
  apply solves4_add fourLeaf0_13
  apply solves4_add fourLeaf0_14
  apply solves4_add fourLeaf0_15
  apply solves4_add fourLeaf0_16
  apply solves4_add fourLeaf0_17
  apply solves4_add fourLeaf0_18
  exact solves4_nil _
theorem fourTest0 : tested4 fourR0 := by unfold tested4; decide +kernel
def fourS1 : FourNat := ![1,3,5,9]
def fourR1 : List FourNat := [![1,1,5,1],![1,1,1,5],![1,5,3,2],![5,4,3,3],![6,6,1,1],![1,5,1,4],![1,1,4,4],![4,2,3,4],![5,2,4,3],![8,3,2,3],![3,3,4,2],![7,4,1,2],![1,4,4,1],![6,5,3,1]]
theorem fourLeaf1_0 : Solved (shape4 fourS1 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 5 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf1_1 : Solved (shape4 fourS1 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 9 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf1_2 : Solved (shape4 fourS1 ![1,5,3,2]) := by
  apply symmetry (k := 51) (q := [(1,3),(25,5),(53,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW985 _ (by decide +kernel)
theorem fourLeaf1_3 : Solved (shape4 fourS1 ![5,4,3,3]) := by
  apply symmetry (k := 51) (q := [(1,3),(25,4),(51,5),(53,3)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW982 _ (by decide +kernel)
theorem fourLeaf1_4 : Solved (shape4 fourS1 ![6,6,1,1]) := by
  apply symmetry (k := 51) (q := [(1,1),(25,6),(51,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW25 _ (by decide +kernel)
theorem fourLeaf1_5 : Solved (shape4 fourS1 ![1,5,1,4]) := by
  apply symmetry (k := 51) (q := [(1,1),(25,5),(53,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW282 _ (by decide +kernel)
theorem fourLeaf1_6 : Solved (shape4 fourS1 ![1,1,4,4]) := by
  apply symmetry (k := 43) (q := [(1,1),(3,4),(41,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW135 _ (by decide +kernel)
theorem fourLeaf1_7 : Solved (shape4 fourS1 ![4,2,3,4]) := by
  apply symmetry (k := 43) (q := [(1,2),(3,4),(41,3),(43,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW340 _ (by decide +kernel)
theorem fourLeaf1_8 : Solved (shape4 fourS1 ![5,2,4,3]) := by
  apply symmetry (k := 43) (q := [(1,2),(3,3),(41,4),(43,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW331 _ (by decide +kernel)
theorem fourLeaf1_9 : Solved (shape4 fourS1 ![8,3,2,3]) := by
  apply symmetry (k := 51) (q := [(1,2),(25,3),(51,8),(53,3)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW636 _ (by decide +kernel)
theorem fourLeaf1_10 : Solved (shape4 fourS1 ![3,3,4,2]) := by
  apply symmetry (k := 57) (q := [(1,2),(29,4),(43,3),(57,3)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW673 _ (by decide +kernel)
theorem fourLeaf1_11 : Solved (shape4 fourS1 ![7,4,1,2]) := by
  apply symmetry (k := 51) (q := [(1,1),(25,4),(51,7),(53,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW280 _ (by decide +kernel)
theorem fourLeaf1_12 : Solved (shape4 fourS1 ![1,4,4,1]) := by
  apply symmetry (k := 57) (q := [(1,1),(29,4),(43,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW306 _ (by decide +kernel)
theorem fourLeaf1_13 : Solved (shape4 fourS1 ![6,5,3,1]) := by
  apply symmetry (k := 57) (q := [(1,1),(29,3),(43,5),(57,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW300 _ (by decide +kernel)
theorem fourB1 : Solves4 fourS1 fourR1 := by
  unfold fourR1
  apply solves4_add fourLeaf1_0
  apply solves4_add fourLeaf1_1
  apply solves4_add fourLeaf1_2
  apply solves4_add fourLeaf1_3
  apply solves4_add fourLeaf1_4
  apply solves4_add fourLeaf1_5
  apply solves4_add fourLeaf1_6
  apply solves4_add fourLeaf1_7
  apply solves4_add fourLeaf1_8
  apply solves4_add fourLeaf1_9
  apply solves4_add fourLeaf1_10
  apply solves4_add fourLeaf1_11
  apply solves4_add fourLeaf1_12
  apply solves4_add fourLeaf1_13
  exact solves4_nil _
theorem fourTest1 : tested4 fourR1 := by unfold tested4; decide +kernel
def fourS2 : FourNat := ![1,3,7,9]
def fourR2 : List FourNat := [![1,1,5,1],![1,1,1,5],![5,4,1,3],![7,3,1,2],![6,1,1,4],![8,2,1,3],![1,4,4,1],![1,5,3,1],![1,6,2,1],![1,7,1,1]]
theorem fourLeaf2_0 : Solved (shape4 fourS2 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 7 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf2_1 : Solved (shape4 fourS2 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 9 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf2_2 : Solved (shape4 fourS2 ![5,4,1,3]) := by
  apply symmetry (k := 43) (q := [(1,4),(3,3),(43,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1017 _ (by decide +kernel)
theorem fourLeaf2_3 : Solved (shape4 fourS2 ![7,3,1,2]) := by
  apply symmetry (k := 43) (q := [(1,3),(3,2),(43,7)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW720 _ (by decide +kernel)
theorem fourLeaf2_4 : Solved (shape4 fourS2 ![6,1,1,4]) := by
  apply symmetry (k := 43) (q := [(1,1),(3,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW136 _ (by decide +kernel)
theorem fourLeaf2_5 : Solved (shape4 fourS2 ![8,2,1,3]) := by
  apply symmetry (k := 43) (q := [(1,2),(3,3),(43,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW332 _ (by decide +kernel)
theorem fourLeaf2_6 : Solved (shape4 fourS2 ![1,4,4,1]) := by
  apply symmetry (k := 57) (q := [(1,1),(15,4),(43,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW210 _ (by decide +kernel)
theorem fourLeaf2_7 : Solved (shape4 fourS2 ![1,5,3,1]) := by
  apply symmetry (k := 57) (q := [(1,1),(15,3),(43,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW203 _ (by decide +kernel)
theorem fourLeaf2_8 : Solved (shape4 fourS2 ![1,6,2,1]) := by
  apply symmetry (k := 57) (q := [(1,1),(15,2),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW200 _ (by decide +kernel)
theorem fourLeaf2_9 : Solved (shape4 fourS2 ![1,7,1,1]) := by
  apply symmetry (k := 57) (q := [(1,1),(15,1),(43,7)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW198 _ (by decide +kernel)
theorem fourB2 : Solves4 fourS2 fourR2 := by
  unfold fourR2
  apply solves4_add fourLeaf2_0
  apply solves4_add fourLeaf2_1
  apply solves4_add fourLeaf2_2
  apply solves4_add fourLeaf2_3
  apply solves4_add fourLeaf2_4
  apply solves4_add fourLeaf2_5
  apply solves4_add fourLeaf2_6
  apply solves4_add fourLeaf2_7
  apply solves4_add fourLeaf2_8
  apply solves4_add fourLeaf2_9
  exact solves4_nil _
theorem fourTest2 : tested4 fourR2 := by unfold tested4; decide +kernel
def fourS3 : FourNat := ![1,3,7,11]
def fourR3 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,1,4,4],![5,3,3,4],![1,4,4,3],![2,3,4,3],![2,4,2,4],![2,4,3,3],![3,3,4,2],![8,2,1,3],![4,4,3,2],![5,4,4,1]]
theorem fourLeaf3_0 : Solved (shape4 fourS3 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 7 11 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf3_1 : Solved (shape4 fourS3 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 7 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf3_2 : Solved (shape4 fourS3 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 11 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf3_3 : Solved (shape4 fourS3 ![1,1,4,4]) := by
  apply symmetry (k := 35) (q := [(1,4),(11,4),(35,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1045 _ (by decide +kernel)
theorem fourLeaf3_4 : Solved (shape4 fourS3 ![5,3,3,4]) := by
  apply symmetry (k := 55) (q := [(1,3),(35,4),(37,3),(55,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1008 _ (by decide +kernel)
theorem fourLeaf3_5 : Solved (shape4 fourS3 ![1,4,4,3]) := by
  apply symmetry (k := 35) (q := [(1,3),(11,4),(23,4),(35,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW846 _ (by decide +kernel)
theorem fourLeaf3_6 : Solved (shape4 fourS3 ![2,3,4,3]) := by
  apply symmetry (k := 35) (q := [(1,3),(11,4),(23,3),(35,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW845 _ (by decide +kernel)
theorem fourLeaf3_7 : Solved (shape4 fourS3 ![2,4,2,4]) := by
  apply symmetry (k := 55) (q := [(1,2),(35,4),(37,4),(55,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW700 _ (by decide +kernel)
theorem fourLeaf3_8 : Solved (shape4 fourS3 ![2,4,3,3]) := by
  apply symmetry (k := 35) (q := [(1,3),(11,3),(23,4),(35,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW836 _ (by decide +kernel)
theorem fourLeaf3_9 : Solved (shape4 fourS3 ![3,3,4,2]) := by
  apply symmetry (k := 35) (q := [(1,2),(11,4),(23,3),(35,3)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW432 _ (by decide +kernel)
theorem fourLeaf3_10 : Solved (shape4 fourS3 ![8,2,1,3]) := by
  apply symmetry (k := 43) (q := [(1,2),(39,3),(43,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW706 _ (by decide +kernel)
theorem fourLeaf3_11 : Solved (shape4 fourS3 ![4,4,3,2]) := by
  apply symmetry (k := 35) (q := [(1,2),(11,3),(23,4),(35,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW421 _ (by decide +kernel)
theorem fourLeaf3_12 : Solved (shape4 fourS3 ![5,4,4,1]) := by
  apply symmetry (k := 35) (q := [(1,1),(11,4),(23,4),(35,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW161 _ (by decide +kernel)
theorem fourB3 : Solves4 fourS3 fourR3 := by
  unfold fourR3
  apply solves4_add fourLeaf3_0
  apply solves4_add fourLeaf3_1
  apply solves4_add fourLeaf3_2
  apply solves4_add fourLeaf3_3
  apply solves4_add fourLeaf3_4
  apply solves4_add fourLeaf3_5
  apply solves4_add fourLeaf3_6
  apply solves4_add fourLeaf3_7
  apply solves4_add fourLeaf3_8
  apply solves4_add fourLeaf3_9
  apply solves4_add fourLeaf3_10
  apply solves4_add fourLeaf3_11
  apply solves4_add fourLeaf3_12
  exact solves4_nil _
theorem fourTest3 : tested4 fourR3 := by unfold tested4; decide +kernel
def fourS4 : FourNat := ![1,3,9,11]
def fourR4 : List FourNat := [![1,1,5,1],![1,1,1,5],![1,4,3,4],![2,3,4,4],![6,1,1,3],![1,5,1,1],![8,3,1,2],![6,4,1,1]]
theorem fourLeaf4_0 : Solved (shape4 fourS4 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 9 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf4_1 : Solved (shape4 fourS4 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 11 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf4_2 : Solved (shape4 fourS4 ![1,4,3,4]) := by
  apply symmetry (k := 43) (q := [(1,4),(3,3),(39,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1015 _ (by decide +kernel)
theorem fourLeaf4_3 : Solved (shape4 fourS4 ![2,3,4,4]) := by
  apply symmetry (k := 43) (q := [(1,3),(3,4),(39,4),(43,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW729 _ (by decide +kernel)
theorem fourLeaf4_4 : Solved (shape4 fourS4 ![6,1,1,3]) := by
  apply symmetry (k := 35) (q := [(1,3),(23,1),(35,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW972 _ (by decide +kernel)
theorem fourLeaf4_5 : Solved (shape4 fourS4 ![1,5,1,1]) := by
  apply symmetry (k := 35) (q := [(1,1),(23,5),(35,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW275 _ (by decide +kernel)
theorem fourLeaf4_6 : Solved (shape4 fourS4 ![8,3,1,2]) := by
  apply symmetry (k := 35) (q := [(1,2),(23,3),(35,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW619 _ (by decide +kernel)
theorem fourLeaf4_7 : Solved (shape4 fourS4 ![6,4,1,1]) := by
  apply symmetry (k := 35) (q := [(1,1),(23,4),(35,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW273 _ (by decide +kernel)
theorem fourB4 : Solves4 fourS4 fourR4 := by
  unfold fourR4
  apply solves4_add fourLeaf4_0
  apply solves4_add fourLeaf4_1
  apply solves4_add fourLeaf4_2
  apply solves4_add fourLeaf4_3
  apply solves4_add fourLeaf4_4
  apply solves4_add fourLeaf4_5
  apply solves4_add fourLeaf4_6
  apply solves4_add fourLeaf4_7
  exact solves4_nil _
theorem fourTest4 : tested4 fourR4 := by unfold tested4; decide +kernel
def fourS5 : FourNat := ![1,3,9,13]
def fourR5 : List FourNat := [![1,1,5,1],![1,1,1,5],![5,4,3,1],![7,3,2,1],![6,1,4,1],![8,2,3,1],![1,4,1,4],![1,5,1,3],![1,6,1,2],![1,7,1,1]]
theorem fourLeaf5_0 : Solved (shape4 fourS5 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 9 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf5_1 : Solved (shape4 fourS5 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 13 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf5_2 : Solved (shape4 fourS5 ![5,4,3,1]) := by
  apply symmetry (k := 43) (q := [(1,4),(3,3),(43,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1017 _ (by decide +kernel)
theorem fourLeaf5_3 : Solved (shape4 fourS5 ![7,3,2,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(3,2),(43,7)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW720 _ (by decide +kernel)
theorem fourLeaf5_4 : Solved (shape4 fourS5 ![6,1,4,1]) := by
  apply symmetry (k := 43) (q := [(1,1),(3,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW136 _ (by decide +kernel)
theorem fourLeaf5_5 : Solved (shape4 fourS5 ![8,2,3,1]) := by
  apply symmetry (k := 43) (q := [(1,2),(3,3),(43,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW332 _ (by decide +kernel)
theorem fourLeaf5_6 : Solved (shape4 fourS5 ![1,4,1,4]) := by
  apply symmetry (k := 57) (q := [(1,1),(27,4),(43,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW293 _ (by decide +kernel)
theorem fourLeaf5_7 : Solved (shape4 fourS5 ![1,5,1,3]) := by
  apply symmetry (k := 57) (q := [(1,1),(27,3),(43,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW289 _ (by decide +kernel)
theorem fourLeaf5_8 : Solved (shape4 fourS5 ![1,6,1,2]) := by
  apply symmetry (k := 57) (q := [(1,1),(27,2),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW286 _ (by decide +kernel)
theorem fourLeaf5_9 : Solved (shape4 fourS5 ![1,7,1,1]) := by
  apply symmetry (k := 59) (q := [(1,1),(19,1),(49,7)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW232 _ (by decide +kernel)
theorem fourB5 : Solves4 fourS5 fourR5 := by
  unfold fourR5
  apply solves4_add fourLeaf5_0
  apply solves4_add fourLeaf5_1
  apply solves4_add fourLeaf5_2
  apply solves4_add fourLeaf5_3
  apply solves4_add fourLeaf5_4
  apply solves4_add fourLeaf5_5
  apply solves4_add fourLeaf5_6
  apply solves4_add fourLeaf5_7
  apply solves4_add fourLeaf5_8
  apply solves4_add fourLeaf5_9
  exact solves4_nil _
theorem fourTest5 : tested4 fourR5 := by unfold tested4; decide +kernel
def fourS6 : FourNat := ![1,3,11,13]
def fourR6 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,1,4,4],![6,1,3,1],![8,3,2,1],![6,4,1,1]]
theorem fourLeaf6_0 : Solved (shape4 fourS6 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 11 13 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf6_1 : Solved (shape4 fourS6 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 11 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf6_2 : Solved (shape4 fourS6 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 13 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf6_3 : Solved (shape4 fourS6 ![1,1,4,4]) := by
  apply symmetry (k := 59) (q := [(1,4),(9,4),(49,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1042 _ (by decide +kernel)
theorem fourLeaf6_4 : Solved (shape4 fourS6 ![6,1,3,1]) := by
  apply symmetry (k := 35) (q := [(1,3),(23,1),(35,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW972 _ (by decide +kernel)
theorem fourLeaf6_5 : Solved (shape4 fourS6 ![8,3,2,1]) := by
  apply symmetry (k := 35) (q := [(1,2),(23,3),(35,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW619 _ (by decide +kernel)
theorem fourLeaf6_6 : Solved (shape4 fourS6 ![6,4,1,1]) := by
  apply symmetry (k := 35) (q := [(1,1),(23,4),(35,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW273 _ (by decide +kernel)
theorem fourB6 : Solves4 fourS6 fourR6 := by
  unfold fourR6
  apply solves4_add fourLeaf6_0
  apply solves4_add fourLeaf6_1
  apply solves4_add fourLeaf6_2
  apply solves4_add fourLeaf6_3
  apply solves4_add fourLeaf6_4
  apply solves4_add fourLeaf6_5
  apply solves4_add fourLeaf6_6
  exact solves4_nil _
theorem fourTest6 : tested4 fourR6 := by unfold tested4; decide +kernel
def fourS7 : FourNat := ![1,3,11,15]
def fourR7 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,1,4],![1,3,4,4],![6,1,1,3],![7,1,1,2],![8,1,1,1]]
theorem fourLeaf7_0 : Solved (shape4 fourS7 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 15 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf7_1 : Solved (shape4 fourS7 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 11 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf7_2 : Solved (shape4 fourS7 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 15 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf7_3 : Solved (shape4 fourS7 ![1,4,1,4]) := by
  apply symmetry (k := 43) (q := [(1,4),(5,4),(39,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1025 _ (by decide +kernel)
theorem fourLeaf7_4 : Solved (shape4 fourS7 ![1,3,4,4]) := by
  apply symmetry (k := 43) (q := [(1,3),(5,4),(39,4),(43,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW772 _ (by decide +kernel)
theorem fourLeaf7_5 : Solved (shape4 fourS7 ![6,1,1,3]) := by
  apply symmetry (k := 17) (q := [(1,3),(17,6),(51,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW929 _ (by decide +kernel)
theorem fourLeaf7_6 : Solved (shape4 fourS7 ![7,1,1,2]) := by
  apply symmetry (k := 17) (q := [(1,2),(17,7),(51,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW548 _ (by decide +kernel)
theorem fourLeaf7_7 : Solved (shape4 fourS7 ![8,1,1,1]) := by
  apply symmetry (k := 17) (q := [(1,1),(17,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW229 _ (by decide +kernel)
theorem fourB7 : Solves4 fourS7 fourR7 := by
  unfold fourR7
  apply solves4_add fourLeaf7_0
  apply solves4_add fourLeaf7_1
  apply solves4_add fourLeaf7_2
  apply solves4_add fourLeaf7_3
  apply solves4_add fourLeaf7_4
  apply solves4_add fourLeaf7_5
  apply solves4_add fourLeaf7_6
  apply solves4_add fourLeaf7_7
  exact solves4_nil _
theorem fourTest7 : tested4 fourR7 := by unfold tested4; decide +kernel
def fourS8 : FourNat := ![1,3,13,15]
def fourR8 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,1,4],![6,3,1,1],![6,1,1,4],![8,2,1,3]]
theorem fourLeaf8_0 : Solved (shape4 fourS8 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 15 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf8_1 : Solved (shape4 fourS8 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 13 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf8_2 : Solved (shape4 fourS8 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 15 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf8_3 : Solved (shape4 fourS8 ![1,4,1,4]) := by
  apply symmetry (k := 43) (q := [(1,4),(5,4),(43,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1027 _ (by decide +kernel)
theorem fourLeaf8_4 : Solved (shape4 fourS8 ![6,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(5,1),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW774 _ (by decide +kernel)
theorem fourLeaf8_5 : Solved (shape4 fourS8 ![6,1,1,4]) := by
  apply symmetry (k := 43) (q := [(1,1),(5,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW145 _ (by decide +kernel)
theorem fourLeaf8_6 : Solved (shape4 fourS8 ![8,2,1,3]) := by
  apply symmetry (k := 43) (q := [(1,2),(5,3),(43,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW358 _ (by decide +kernel)
theorem fourB8 : Solves4 fourS8 fourR8 := by
  unfold fourR8
  apply solves4_add fourLeaf8_0
  apply solves4_add fourLeaf8_1
  apply solves4_add fourLeaf8_2
  apply solves4_add fourLeaf8_3
  apply solves4_add fourLeaf8_4
  apply solves4_add fourLeaf8_5
  apply solves4_add fourLeaf8_6
  exact solves4_nil _
theorem fourTest8 : tested4 fourR8 := by unfold tested4; decide +kernel
def fourS9 : FourNat := ![1,3,13,17]
def fourR9 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![5,1,1,4],![6,1,1,3],![7,1,1,2],![8,1,1,1]]
theorem fourLeaf9_0 : Solved (shape4 fourS9 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 17 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf9_1 : Solved (shape4 fourS9 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 13 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf9_2 : Solved (shape4 fourS9 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 17 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf9_3 : Solved (shape4 fourS9 ![5,1,1,4]) := by
  apply symmetry (k := 15) (q := [(1,4),(15,5),(45,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1057 _ (by decide +kernel)
theorem fourLeaf9_4 : Solved (shape4 fourS9 ![6,1,1,3]) := by
  apply symmetry (k := 15) (q := [(1,3),(15,6),(45,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW912 _ (by decide +kernel)
theorem fourLeaf9_5 : Solved (shape4 fourS9 ![7,1,1,2]) := by
  apply symmetry (k := 15) (q := [(1,2),(15,7),(45,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW519 _ (by decide +kernel)
theorem fourLeaf9_6 : Solved (shape4 fourS9 ![8,1,1,1]) := by
  apply symmetry (k := 15) (q := [(1,1),(15,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW213 _ (by decide +kernel)
theorem fourB9 : Solves4 fourS9 fourR9 := by
  unfold fourR9
  apply solves4_add fourLeaf9_0
  apply solves4_add fourLeaf9_1
  apply solves4_add fourLeaf9_2
  apply solves4_add fourLeaf9_3
  apply solves4_add fourLeaf9_4
  apply solves4_add fourLeaf9_5
  apply solves4_add fourLeaf9_6
  exact solves4_nil _
theorem fourTest9 : tested4 fourR9 := by unfold tested4; decide +kernel
end H17Proof
