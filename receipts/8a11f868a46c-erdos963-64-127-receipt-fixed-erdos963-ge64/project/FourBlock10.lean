import FourRulesCore
import TripleRule
namespace H17Proof
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def fourS10 : FourNat := ![1,3,15,17]
def fourR10 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,4,1],![1,3,4,4],![6,1,3,1],![7,1,2,2],![8,1,1,1]]
theorem fourLeaf10_0 : Solved (shape4 fourS10 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 15 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf10_1 : Solved (shape4 fourS10 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 15 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf10_2 : Solved (shape4 fourS10 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 17 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf10_3 : Solved (shape4 fourS10 ![1,4,4,1]) := by
  apply symmetry (k := 43) (q := [(1,4),(5,4),(37,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1024 _ (by decide +kernel)
theorem fourLeaf10_4 : Solved (shape4 fourS10 ![1,3,4,4]) := by
  apply symmetry (k := 43) (q := [(1,3),(5,4),(37,4),(43,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW770 _ (by decide +kernel)
theorem fourLeaf10_5 : Solved (shape4 fourS10 ![6,1,3,1]) := by
  apply symmetry (k := 17) (q := [(1,3),(17,6),(51,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW929 _ (by decide +kernel)
theorem fourLeaf10_6 : Solved (shape4 fourS10 ![7,1,2,2]) := by
  apply symmetry (k := 17) (q := [(1,2),(17,7),(33,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW546 _ (by decide +kernel)
theorem fourLeaf10_7 : Solved (shape4 fourS10 ![8,1,1,1]) := by
  apply symmetry (k := 17) (q := [(1,1),(17,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW229 _ (by decide +kernel)
theorem fourB10 : Solves4 fourS10 fourR10 := by
  unfold fourR10
  apply solves4_add fourLeaf10_0
  apply solves4_add fourLeaf10_1
  apply solves4_add fourLeaf10_2
  apply solves4_add fourLeaf10_3
  apply solves4_add fourLeaf10_4
  apply solves4_add fourLeaf10_5
  apply solves4_add fourLeaf10_6
  apply solves4_add fourLeaf10_7
  exact solves4_nil _
theorem fourTest10 : tested4 fourR10 := by unfold tested4; decide +kernel
def fourS11 : FourNat := ![1,3,15,19]
def fourR11 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,4,1],![6,3,1,1],![6,1,4,1],![8,2,3,1]]
theorem fourLeaf11_0 : Solved (shape4 fourS11 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 15 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf11_1 : Solved (shape4 fourS11 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 15 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf11_2 : Solved (shape4 fourS11 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 19 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf11_3 : Solved (shape4 fourS11 ![1,4,4,1]) := by
  apply symmetry (k := 43) (q := [(1,4),(5,4),(43,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1027 _ (by decide +kernel)
theorem fourLeaf11_4 : Solved (shape4 fourS11 ![6,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(5,1),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW774 _ (by decide +kernel)
theorem fourLeaf11_5 : Solved (shape4 fourS11 ![6,1,4,1]) := by
  apply symmetry (k := 43) (q := [(1,1),(5,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW145 _ (by decide +kernel)
theorem fourLeaf11_6 : Solved (shape4 fourS11 ![8,2,3,1]) := by
  apply symmetry (k := 43) (q := [(1,2),(5,3),(43,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW358 _ (by decide +kernel)
theorem fourB11 : Solves4 fourS11 fourR11 := by
  unfold fourR11
  apply solves4_add fourLeaf11_0
  apply solves4_add fourLeaf11_1
  apply solves4_add fourLeaf11_2
  apply solves4_add fourLeaf11_3
  apply solves4_add fourLeaf11_4
  apply solves4_add fourLeaf11_5
  apply solves4_add fourLeaf11_6
  exact solves4_nil _
theorem fourTest11 : tested4 fourR11 := by unfold tested4; decide +kernel
def fourS12 : FourNat := ![1,3,17,19]
def fourR12 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![5,1,4,4],![6,1,3,1],![7,1,2,2],![8,1,1,1]]
theorem fourLeaf12_0 : Solved (shape4 fourS12 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 17 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf12_1 : Solved (shape4 fourS12 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 17 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf12_2 : Solved (shape4 fourS12 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 19 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf12_3 : Solved (shape4 fourS12 ![5,1,4,4]) := by
  apply symmetry (k := 15) (q := [(1,4),(15,5),(29,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1056 _ (by decide +kernel)
theorem fourLeaf12_4 : Solved (shape4 fourS12 ![6,1,3,1]) := by
  apply symmetry (k := 15) (q := [(1,3),(15,6),(45,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW912 _ (by decide +kernel)
theorem fourLeaf12_5 : Solved (shape4 fourS12 ![7,1,2,2]) := by
  apply symmetry (k := 15) (q := [(1,2),(15,7),(29,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW517 _ (by decide +kernel)
theorem fourLeaf12_6 : Solved (shape4 fourS12 ![8,1,1,1]) := by
  apply symmetry (k := 15) (q := [(1,1),(15,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW213 _ (by decide +kernel)
theorem fourB12 : Solves4 fourS12 fourR12 := by
  unfold fourR12
  apply solves4_add fourLeaf12_0
  apply solves4_add fourLeaf12_1
  apply solves4_add fourLeaf12_2
  apply solves4_add fourLeaf12_3
  apply solves4_add fourLeaf12_4
  apply solves4_add fourLeaf12_5
  apply solves4_add fourLeaf12_6
  exact solves4_nil _
theorem fourTest12 : tested4 fourR12 := by unfold tested4; decide +kernel
def fourS13 : FourNat := ![1,3,17,21]
def fourR13 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,1,4],![1,2,3,4],![2,4,3,3],![1,3,4,2],![1,1,4,4],![2,2,4,3],![8,1,2,1]]
theorem fourLeaf13_0 : Solved (shape4 fourS13 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 17 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf13_1 : Solved (shape4 fourS13 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 17 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf13_2 : Solved (shape4 fourS13 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 21 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf13_3 : Solved (shape4 fourS13 ![1,4,1,4]) := by
  apply symmetry (k := 43) (q := [(1,4),(7,4),(37,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1033 _ (by decide +kernel)
theorem fourLeaf13_4 : Solved (shape4 fourS13 ![1,2,3,4]) := by
  apply symmetry (k := 43) (q := [(1,2),(7,4),(37,3),(43,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW390 _ (by decide +kernel)
theorem fourLeaf13_5 : Solved (shape4 fourS13 ![2,4,3,3]) := by
  apply symmetry (k := 61) (q := [(1,3),(13,3),(55,4),(61,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW882 _ (by decide +kernel)
theorem fourLeaf13_6 : Solved (shape4 fourS13 ![1,3,4,2]) := by
  apply symmetry (k := 61) (q := [(1,2),(13,4),(55,3),(61,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW489 _ (by decide +kernel)
theorem fourLeaf13_7 : Solved (shape4 fourS13 ![1,1,4,4]) := by
  apply symmetry (k := 43) (q := [(1,1),(7,4),(37,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW150 _ (by decide +kernel)
theorem fourLeaf13_8 : Solved (shape4 fourS13 ![2,2,4,3]) := by
  apply symmetry (k := 43) (q := [(1,2),(7,3),(37,4),(43,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW383 _ (by decide +kernel)
theorem fourLeaf13_9 : Solved (shape4 fourS13 ![8,1,2,1]) := by
  apply symmetry (k := 15) (q := [(1,2),(15,8),(45,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW522 _ (by decide +kernel)
theorem fourB13 : Solves4 fourS13 fourR13 := by
  unfold fourR13
  apply solves4_add fourLeaf13_0
  apply solves4_add fourLeaf13_1
  apply solves4_add fourLeaf13_2
  apply solves4_add fourLeaf13_3
  apply solves4_add fourLeaf13_4
  apply solves4_add fourLeaf13_5
  apply solves4_add fourLeaf13_6
  apply solves4_add fourLeaf13_7
  apply solves4_add fourLeaf13_8
  apply solves4_add fourLeaf13_9
  exact solves4_nil _
theorem fourTest13 : tested4 fourR13 := by unfold tested4; decide +kernel
def fourS14 : FourNat := ![1,3,19,21]
def fourR14 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,1,4],![6,3,1,1],![6,1,1,4],![8,2,1,3]]
theorem fourLeaf14_0 : Solved (shape4 fourS14 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 19 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf14_1 : Solved (shape4 fourS14 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 19 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf14_2 : Solved (shape4 fourS14 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 21 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf14_3 : Solved (shape4 fourS14 ![1,4,1,4]) := by
  apply symmetry (k := 43) (q := [(1,4),(7,4),(43,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1035 _ (by decide +kernel)
theorem fourLeaf14_4 : Solved (shape4 fourS14 ![6,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(7,1),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW805 _ (by decide +kernel)
theorem fourLeaf14_5 : Solved (shape4 fourS14 ![6,1,1,4]) := by
  apply symmetry (k := 43) (q := [(1,1),(7,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW152 _ (by decide +kernel)
theorem fourLeaf14_6 : Solved (shape4 fourS14 ![8,2,1,3]) := by
  apply symmetry (k := 43) (q := [(1,2),(7,3),(43,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW386 _ (by decide +kernel)
theorem fourB14 : Solves4 fourS14 fourR14 := by
  unfold fourR14
  apply solves4_add fourLeaf14_0
  apply solves4_add fourLeaf14_1
  apply solves4_add fourLeaf14_2
  apply solves4_add fourLeaf14_3
  apply solves4_add fourLeaf14_4
  apply solves4_add fourLeaf14_5
  apply solves4_add fourLeaf14_6
  exact solves4_nil _
theorem fourTest14 : tested4 fourR14 := by unfold tested4; decide +kernel
def fourS15 : FourNat := ![1,3,19,23]
def fourR15 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,1,4],![6,3,1,1],![6,1,1,4],![8,2,1,3]]
theorem fourLeaf15_0 : Solved (shape4 fourS15 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 19 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf15_1 : Solved (shape4 fourS15 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 19 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf15_2 : Solved (shape4 fourS15 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 23 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf15_3 : Solved (shape4 fourS15 ![1,4,1,4]) := by
  apply symmetry (k := 39) (q := [(1,4),(11,4),(27,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1046 _ (by decide +kernel)
theorem fourLeaf15_4 : Solved (shape4 fourS15 ![6,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(35,1),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1009 _ (by decide +kernel)
theorem fourLeaf15_5 : Solved (shape4 fourS15 ![6,1,1,4]) := by
  apply symmetry (k := 43) (q := [(1,1),(35,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW324 _ (by decide +kernel)
theorem fourLeaf15_6 : Solved (shape4 fourS15 ![8,2,1,3]) := by
  apply symmetry (k := 43) (q := [(1,2),(35,3),(43,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW698 _ (by decide +kernel)
theorem fourB15 : Solves4 fourS15 fourR15 := by
  unfold fourR15
  apply solves4_add fourLeaf15_0
  apply solves4_add fourLeaf15_1
  apply solves4_add fourLeaf15_2
  apply solves4_add fourLeaf15_3
  apply solves4_add fourLeaf15_4
  apply solves4_add fourLeaf15_5
  apply solves4_add fourLeaf15_6
  exact solves4_nil _
theorem fourTest15 : tested4 fourR15 := by unfold tested4; decide +kernel
def fourS16 : FourNat := ![1,3,21,23]
def fourR16 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,1,4,4],![1,4,3,4],![6,1,1,3],![8,3,1,2],![6,4,1,1]]
theorem fourLeaf16_0 : Solved (shape4 fourS16 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 21 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf16_1 : Solved (shape4 fourS16 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 21 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf16_2 : Solved (shape4 fourS16 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 23 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf16_3 : Solved (shape4 fourS16 ![1,1,4,4]) := by
  apply symmetry (k := 61) (q := [(1,4),(5,4),(55,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1028 _ (by decide +kernel)
theorem fourLeaf16_4 : Solved (shape4 fourS16 ![1,4,3,4]) := by
  apply symmetry (k := 61) (q := [(1,3),(5,4),(55,4),(61,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW776 _ (by decide +kernel)
theorem fourLeaf16_5 : Solved (shape4 fourS16 ![6,1,1,3]) := by
  apply symmetry (k := 39) (q := [(1,3),(11,1),(39,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW857 _ (by decide +kernel)
theorem fourLeaf16_6 : Solved (shape4 fourS16 ![8,3,1,2]) := by
  apply symmetry (k := 39) (q := [(1,2),(11,3),(39,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW428 _ (by decide +kernel)
theorem fourLeaf16_7 : Solved (shape4 fourS16 ![6,4,1,1]) := by
  apply symmetry (k := 39) (q := [(1,1),(11,4),(39,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW168 _ (by decide +kernel)
theorem fourB16 : Solves4 fourS16 fourR16 := by
  unfold fourR16
  apply solves4_add fourLeaf16_0
  apply solves4_add fourLeaf16_1
  apply solves4_add fourLeaf16_2
  apply solves4_add fourLeaf16_3
  apply solves4_add fourLeaf16_4
  apply solves4_add fourLeaf16_5
  apply solves4_add fourLeaf16_6
  apply solves4_add fourLeaf16_7
  exact solves4_nil _
theorem fourTest16 : tested4 fourR16 := by unfold tested4; decide +kernel
def fourS17 : FourNat := ![1,3,21,25]
def fourR17 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,1,4],![6,3,1,1],![6,1,4,1],![8,2,3,1]]
theorem fourLeaf17_0 : Solved (shape4 fourS17 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 21 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf17_1 : Solved (shape4 fourS17 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 21 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf17_2 : Solved (shape4 fourS17 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 25 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf17_3 : Solved (shape4 fourS17 ![1,4,1,4]) := by
  apply symmetry (k := 41) (q := [(1,4),(5,4),(35,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1023 _ (by decide +kernel)
theorem fourLeaf17_4 : Solved (shape4 fourS17 ![6,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(7,1),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW805 _ (by decide +kernel)
theorem fourLeaf17_5 : Solved (shape4 fourS17 ![6,1,4,1]) := by
  apply symmetry (k := 43) (q := [(1,1),(7,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW152 _ (by decide +kernel)
theorem fourLeaf17_6 : Solved (shape4 fourS17 ![8,2,3,1]) := by
  apply symmetry (k := 43) (q := [(1,2),(7,3),(43,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW386 _ (by decide +kernel)
theorem fourB17 : Solves4 fourS17 fourR17 := by
  unfold fourR17
  apply solves4_add fourLeaf17_0
  apply solves4_add fourLeaf17_1
  apply solves4_add fourLeaf17_2
  apply solves4_add fourLeaf17_3
  apply solves4_add fourLeaf17_4
  apply solves4_add fourLeaf17_5
  apply solves4_add fourLeaf17_6
  exact solves4_nil _
theorem fourTest17 : tested4 fourR17 := by unfold tested4; decide +kernel
def fourS18 : FourNat := ![1,3,23,25]
def fourR18 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,1,4],![6,3,1,1],![6,1,4,1],![8,2,3,1]]
theorem fourLeaf18_0 : Solved (shape4 fourS18 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 23 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf18_1 : Solved (shape4 fourS18 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 23 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf18_2 : Solved (shape4 fourS18 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 25 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf18_3 : Solved (shape4 fourS18 ![1,4,1,4]) := by
  apply symmetry (k := 41) (q := [(1,4),(5,4),(41,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1026 _ (by decide +kernel)
theorem fourLeaf18_4 : Solved (shape4 fourS18 ![6,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(35,1),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1009 _ (by decide +kernel)
theorem fourLeaf18_5 : Solved (shape4 fourS18 ![6,1,4,1]) := by
  apply symmetry (k := 43) (q := [(1,1),(35,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW324 _ (by decide +kernel)
theorem fourLeaf18_6 : Solved (shape4 fourS18 ![8,2,3,1]) := by
  apply symmetry (k := 43) (q := [(1,2),(35,3),(43,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW698 _ (by decide +kernel)
theorem fourB18 : Solves4 fourS18 fourR18 := by
  unfold fourR18
  apply solves4_add fourLeaf18_0
  apply solves4_add fourLeaf18_1
  apply solves4_add fourLeaf18_2
  apply solves4_add fourLeaf18_3
  apply solves4_add fourLeaf18_4
  apply solves4_add fourLeaf18_5
  apply solves4_add fourLeaf18_6
  exact solves4_nil _
theorem fourTest18 : tested4 fourR18 := by unfold tested4; decide +kernel
def fourS19 : FourNat := ![1,3,23,27]
def fourR19 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,1,4],![1,3,4,4],![6,1,1,3],![7,1,1,2],![8,1,1,1]]
theorem fourLeaf19_0 : Solved (shape4 fourS19 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 23 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf19_1 : Solved (shape4 fourS19 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 23 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf19_2 : Solved (shape4 fourS19 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 27 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf19_3 : Solved (shape4 fourS19 ![1,4,1,4]) := by
  apply symmetry (k := 43) (q := [(1,4),(9,4),(35,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1041 _ (by decide +kernel)
theorem fourLeaf19_4 : Solved (shape4 fourS19 ![1,3,4,4]) := by
  apply symmetry (k := 43) (q := [(1,3),(9,4),(35,4),(43,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW825 _ (by decide +kernel)
theorem fourLeaf19_5 : Solved (shape4 fourS19 ![6,1,1,3]) := by
  apply symmetry (k := 19) (q := [(1,3),(19,6),(53,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW954 _ (by decide +kernel)
theorem fourLeaf19_6 : Solved (shape4 fourS19 ![7,1,1,2]) := by
  apply symmetry (k := 19) (q := [(1,2),(19,7),(53,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW596 _ (by decide +kernel)
theorem fourLeaf19_7 : Solved (shape4 fourS19 ![8,1,1,1]) := by
  apply symmetry (k := 19) (q := [(1,1),(19,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW17 _ (by decide +kernel)
theorem fourB19 : Solves4 fourS19 fourR19 := by
  unfold fourR19
  apply solves4_add fourLeaf19_0
  apply solves4_add fourLeaf19_1
  apply solves4_add fourLeaf19_2
  apply solves4_add fourLeaf19_3
  apply solves4_add fourLeaf19_4
  apply solves4_add fourLeaf19_5
  apply solves4_add fourLeaf19_6
  apply solves4_add fourLeaf19_7
  exact solves4_nil _
theorem fourTest19 : tested4 fourR19 := by unfold tested4; decide +kernel
end H17Proof
