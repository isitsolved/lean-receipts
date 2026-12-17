import FourRulesCore
import TripleRule
namespace H17Proof
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def fourS30 : FourNat := ![1,3,35,37]
def fourR30 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,1,4],![6,3,1,1],![6,1,4,1],![8,2,3,1]]
theorem fourLeaf30_0 : Solved (shape4 fourS30 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 35 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf30_1 : Solved (shape4 fourS30 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 35 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf30_2 : Solved (shape4 fourS30 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 37 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf30_3 : Solved (shape4 fourS30 ![1,4,1,4]) := by
  apply symmetry (k := 45) (q := [(1,4),(7,4),(39,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1034 _ (by decide +kernel)
theorem fourLeaf30_4 : Solved (shape4 fourS30 ![6,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(31,1),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1004 _ (by decide +kernel)
theorem fourLeaf30_5 : Solved (shape4 fourS30 ![6,1,4,1]) := by
  apply symmetry (k := 43) (q := [(1,1),(31,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW319 _ (by decide +kernel)
theorem fourLeaf30_6 : Solved (shape4 fourS30 ![8,2,3,1]) := by
  apply symmetry (k := 43) (q := [(1,2),(31,3),(43,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW684 _ (by decide +kernel)
theorem fourB30 : Solves4 fourS30 fourR30 := by
  unfold fourR30
  apply solves4_add fourLeaf30_0
  apply solves4_add fourLeaf30_1
  apply solves4_add fourLeaf30_2
  apply solves4_add fourLeaf30_3
  apply solves4_add fourLeaf30_4
  apply solves4_add fourLeaf30_5
  apply solves4_add fourLeaf30_6
  exact solves4_nil _
theorem fourTest30 : tested4 fourR30 := by unfold tested4; decide +kernel
def fourS31 : FourNat := ![1,3,35,39]
def fourR31 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![5,1,4,1],![6,1,3,1],![7,1,2,1],![8,1,1,1]]
theorem fourLeaf31_0 : Solved (shape4 fourS31 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 35 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf31_1 : Solved (shape4 fourS31 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 35 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf31_2 : Solved (shape4 fourS31 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 39 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf31_3 : Solved (shape4 fourS31 ![5,1,4,1]) := by
  apply symmetry (k := 11) (q := [(1,4),(11,5),(33,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1049 _ (by decide +kernel)
theorem fourLeaf31_4 : Solved (shape4 fourS31 ![6,1,3,1]) := by
  apply symmetry (k := 11) (q := [(1,3),(11,6),(33,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW862 _ (by decide +kernel)
theorem fourLeaf31_5 : Solved (shape4 fourS31 ![7,1,2,1]) := by
  apply symmetry (k := 11) (q := [(1,2),(11,7),(33,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW453 _ (by decide +kernel)
theorem fourLeaf31_6 : Solved (shape4 fourS31 ![8,1,1,1]) := by
  apply symmetry (k := 11) (q := [(1,1),(11,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW16 _ (by decide +kernel)
theorem fourB31 : Solves4 fourS31 fourR31 := by
  unfold fourR31
  apply solves4_add fourLeaf31_0
  apply solves4_add fourLeaf31_1
  apply solves4_add fourLeaf31_2
  apply solves4_add fourLeaf31_3
  apply solves4_add fourLeaf31_4
  apply solves4_add fourLeaf31_5
  apply solves4_add fourLeaf31_6
  exact solves4_nil _
theorem fourTest31 : tested4 fourR31 := by unfold tested4; decide +kernel
def fourS32 : FourNat := ![1,3,37,39]
def fourR32 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,4,1],![6,3,1,1],![6,1,1,4],![8,2,1,3]]
theorem fourLeaf32_0 : Solved (shape4 fourS32 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 37 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf32_1 : Solved (shape4 fourS32 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 37 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf32_2 : Solved (shape4 fourS32 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 39 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf32_3 : Solved (shape4 fourS32 ![1,4,4,1]) := by
  apply symmetry (k := 45) (q := [(1,4),(7,4),(37,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1033 _ (by decide +kernel)
theorem fourLeaf32_4 : Solved (shape4 fourS32 ![6,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(13,1),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW878 _ (by decide +kernel)
theorem fourLeaf32_5 : Solved (shape4 fourS32 ![6,1,1,4]) := by
  apply symmetry (k := 43) (q := [(1,1),(13,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW194 _ (by decide +kernel)
theorem fourLeaf32_6 : Solved (shape4 fourS32 ![8,2,1,3]) := by
  apply symmetry (k := 43) (q := [(1,2),(13,3),(43,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW471 _ (by decide +kernel)
theorem fourB32 : Solves4 fourS32 fourR32 := by
  unfold fourR32
  apply solves4_add fourLeaf32_0
  apply solves4_add fourLeaf32_1
  apply solves4_add fourLeaf32_2
  apply solves4_add fourLeaf32_3
  apply solves4_add fourLeaf32_4
  apply solves4_add fourLeaf32_5
  apply solves4_add fourLeaf32_6
  exact solves4_nil _
theorem fourTest32 : tested4 fourR32 := by unfold tested4; decide +kernel
def fourS33 : FourNat := ![1,3,37,41]
def fourR33 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,4,1],![6,3,1,1],![6,1,1,4],![8,2,1,3]]
theorem fourLeaf33_0 : Solved (shape4 fourS33 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 37 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf33_1 : Solved (shape4 fourS33 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 37 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf33_2 : Solved (shape4 fourS33 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 41 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf33_3 : Solved (shape4 fourS33 ![1,4,4,1]) := by
  apply symmetry (k := 45) (q := [(1,4),(7,4),(45,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1036 _ (by decide +kernel)
theorem fourLeaf33_4 : Solved (shape4 fourS33 ![6,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(29,1),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW999 _ (by decide +kernel)
theorem fourLeaf33_5 : Solved (shape4 fourS33 ![6,1,1,4]) := by
  apply symmetry (k := 43) (q := [(1,1),(29,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW308 _ (by decide +kernel)
theorem fourLeaf33_6 : Solved (shape4 fourS33 ![8,2,1,3]) := by
  apply symmetry (k := 43) (q := [(1,2),(29,3),(43,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW670 _ (by decide +kernel)
theorem fourB33 : Solves4 fourS33 fourR33 := by
  unfold fourR33
  apply solves4_add fourLeaf33_0
  apply solves4_add fourLeaf33_1
  apply solves4_add fourLeaf33_2
  apply solves4_add fourLeaf33_3
  apply solves4_add fourLeaf33_4
  apply solves4_add fourLeaf33_5
  apply solves4_add fourLeaf33_6
  exact solves4_nil _
theorem fourTest33 : tested4 fourR33 := by unfold tested4; decide +kernel
def fourS34 : FourNat := ![1,3,39,41]
def fourR34 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,4,1],![1,3,4,4],![6,1,3,1],![7,1,2,2],![8,1,1,1]]
theorem fourLeaf34_0 : Solved (shape4 fourS34 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 39 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf34_1 : Solved (shape4 fourS34 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 39 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf34_2 : Solved (shape4 fourS34 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 41 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf34_3 : Solved (shape4 fourS34 ![1,4,4,1]) := by
  apply symmetry (k := 43) (q := [(1,4),(13,4),(29,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1050 _ (by decide +kernel)
theorem fourLeaf34_4 : Solved (shape4 fourS34 ![1,3,4,4]) := by
  apply symmetry (k := 43) (q := [(1,3),(13,4),(29,4),(43,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW885 _ (by decide +kernel)
theorem fourLeaf34_5 : Solved (shape4 fourS34 ![6,1,3,1]) := by
  apply symmetry (k := 23) (q := [(1,3),(23,6),(59,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW976 _ (by decide +kernel)
theorem fourLeaf34_6 : Solved (shape4 fourS34 ![7,1,2,2]) := by
  apply symmetry (k := 23) (q := [(1,2),(23,7),(47,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW631 _ (by decide +kernel)
theorem fourLeaf34_7 : Solved (shape4 fourS34 ![8,1,1,1]) := by
  apply symmetry (k := 23) (q := [(1,1),(23,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW19 _ (by decide +kernel)
theorem fourB34 : Solves4 fourS34 fourR34 := by
  unfold fourR34
  apply solves4_add fourLeaf34_0
  apply solves4_add fourLeaf34_1
  apply solves4_add fourLeaf34_2
  apply solves4_add fourLeaf34_3
  apply solves4_add fourLeaf34_4
  apply solves4_add fourLeaf34_5
  apply solves4_add fourLeaf34_6
  apply solves4_add fourLeaf34_7
  exact solves4_nil _
theorem fourTest34 : tested4 fourR34 := by unfold tested4; decide +kernel
def fourS35 : FourNat := ![1,3,39,43]
def fourR35 : List FourNat := [![1,5,1,1],![1,1,5,1],![5,3,1,1],![6,1,4,1],![6,2,3,1],![7,1,1,1]]
theorem fourLeaf35_0 : Solved (shape4 fourS35 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 39 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf35_1 : Solved (shape4 fourS35 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 39 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf35_2 : Solved (shape4 fourS35 ![5,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(13,1),(43,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW877 _ (by decide +kernel)
theorem fourLeaf35_3 : Solved (shape4 fourS35 ![6,1,4,1]) := by
  apply symmetry (k := 43) (q := [(1,1),(13,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW194 _ (by decide +kernel)
theorem fourLeaf35_4 : Solved (shape4 fourS35 ![6,2,3,1]) := by
  apply symmetry (k := 43) (q := [(1,2),(13,3),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW469 _ (by decide +kernel)
theorem fourLeaf35_5 : Solved (shape4 fourS35 ![7,1,1,1]) := by
  apply symmetry (k := 23) (q := [(1,1),(23,7),(35,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW277 _ (by decide +kernel)
theorem fourB35 : Solves4 fourS35 fourR35 := by
  unfold fourR35
  apply solves4_add fourLeaf35_0
  apply solves4_add fourLeaf35_1
  apply solves4_add fourLeaf35_2
  apply solves4_add fourLeaf35_3
  apply solves4_add fourLeaf35_4
  apply solves4_add fourLeaf35_5
  exact solves4_nil _
theorem fourTest35 : tested4 fourR35 := by unfold tested4; decide +kernel
def fourS36 : FourNat := ![1,3,41,43]
def fourR36 : List FourNat := [![1,5,1,1],![1,1,5,1],![5,3,1,1],![6,1,4,1],![6,2,3,1],![7,1,2,1],![7,1,1,2]]
theorem fourLeaf36_0 : Solved (shape4 fourS36 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 41 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf36_1 : Solved (shape4 fourS36 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 41 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf36_2 : Solved (shape4 fourS36 ![5,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(29,1),(43,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW998 _ (by decide +kernel)
theorem fourLeaf36_3 : Solved (shape4 fourS36 ![6,1,4,1]) := by
  apply symmetry (k := 43) (q := [(1,1),(29,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW308 _ (by decide +kernel)
theorem fourLeaf36_4 : Solved (shape4 fourS36 ![6,2,3,1]) := by
  apply symmetry (k := 43) (q := [(1,2),(29,3),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW668 _ (by decide +kernel)
theorem fourLeaf36_5 : Solved (shape4 fourS36 ![7,1,2,1]) := by
  apply symmetry (k := 43) (q := [(1,1),(29,2),(43,7)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW298 _ (by decide +kernel)
theorem fourLeaf36_6 : Solved (shape4 fourS36 ![7,1,1,2]) := by
  apply symmetry (k := 25) (q := [(1,1),(25,7),(51,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW26 _ (by decide +kernel)
theorem fourB36 : Solves4 fourS36 fourR36 := by
  unfold fourR36
  apply solves4_add fourLeaf36_0
  apply solves4_add fourLeaf36_1
  apply solves4_add fourLeaf36_2
  apply solves4_add fourLeaf36_3
  apply solves4_add fourLeaf36_4
  apply solves4_add fourLeaf36_5
  apply solves4_add fourLeaf36_6
  exact solves4_nil _
theorem fourTest36 : tested4 fourR36 := by unfold tested4; decide +kernel
def fourS37 : FourNat := ![1,3,41,45]
def fourR37 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,1,4],![1,3,4,4],![5,4,3,3],![3,2,3,4],![2,3,4,3],![2,4,4,2],![5,1,4,4],![4,2,4,3],![8,1,2,1]]
theorem fourLeaf37_0 : Solved (shape4 fourS37 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 41 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf37_1 : Solved (shape4 fourS37 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 41 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf37_2 : Solved (shape4 fourS37 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 45 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf37_3 : Solved (shape4 fourS37 ![1,4,1,4]) := by
  apply symmetry (k := 43) (q := [(1,4),(15,4),(43,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1055 _ (by decide +kernel)
theorem fourLeaf37_4 : Solved (shape4 fourS37 ![1,3,4,4]) := by
  apply symmetry (k := 43) (q := [(1,3),(15,4),(29,4),(43,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW910 _ (by decide +kernel)
theorem fourLeaf37_5 : Solved (shape4 fourS37 ![5,4,3,3]) := by
  apply symmetry (k := 37) (q := [(1,3),(17,4),(19,3),(37,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW918 _ (by decide +kernel)
theorem fourLeaf37_6 : Solved (shape4 fourS37 ![3,2,3,4]) := by
  apply symmetry (k := 43) (q := [(1,2),(15,4),(29,3),(43,3)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW509 _ (by decide +kernel)
theorem fourLeaf37_7 : Solved (shape4 fourS37 ![2,3,4,3]) := by
  apply symmetry (k := 43) (q := [(1,3),(15,3),(29,4),(43,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW902 _ (by decide +kernel)
theorem fourLeaf37_8 : Solved (shape4 fourS37 ![2,4,4,2]) := by
  apply symmetry (k := 37) (q := [(1,2),(17,4),(19,4),(37,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW534 _ (by decide +kernel)
theorem fourLeaf37_9 : Solved (shape4 fourS37 ![5,1,4,4]) := by
  apply symmetry (k := 43) (q := [(1,1),(15,4),(29,4),(43,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW208 _ (by decide +kernel)
theorem fourLeaf37_10 : Solved (shape4 fourS37 ![4,2,4,3]) := by
  apply symmetry (k := 43) (q := [(1,2),(15,3),(29,4),(43,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW501 _ (by decide +kernel)
theorem fourLeaf37_11 : Solved (shape4 fourS37 ![8,1,2,1]) := by
  apply symmetry (k := 25) (q := [(1,2),(25,8),(27,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW651 _ (by decide +kernel)
theorem fourB37 : Solves4 fourS37 fourR37 := by
  unfold fourR37
  apply solves4_add fourLeaf37_0
  apply solves4_add fourLeaf37_1
  apply solves4_add fourLeaf37_2
  apply solves4_add fourLeaf37_3
  apply solves4_add fourLeaf37_4
  apply solves4_add fourLeaf37_5
  apply solves4_add fourLeaf37_6
  apply solves4_add fourLeaf37_7
  apply solves4_add fourLeaf37_8
  apply solves4_add fourLeaf37_9
  apply solves4_add fourLeaf37_10
  apply solves4_add fourLeaf37_11
  exact solves4_nil _
theorem fourTest37 : tested4 fourR37 := by unfold tested4; decide +kernel
def fourS38 : FourNat := ![1,3,43,45]
def fourR38 : List FourNat := [![1,5,1,1],![1,1,1,5],![5,3,1,1],![6,1,1,4],![6,2,1,3],![7,1,1,2],![7,2,1,1],![8,1,1,1]]
theorem fourLeaf38_0 : Solved (shape4 fourS38 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 43 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf38_1 : Solved (shape4 fourS38 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 45 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf38_2 : Solved (shape4 fourS38 ![5,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(15,1),(43,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW904 _ (by decide +kernel)
theorem fourLeaf38_3 : Solved (shape4 fourS38 ![6,1,1,4]) := by
  apply symmetry (k := 43) (q := [(1,1),(15,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW212 _ (by decide +kernel)
theorem fourLeaf38_4 : Solved (shape4 fourS38 ![6,2,1,3]) := by
  apply symmetry (k := 43) (q := [(1,2),(15,3),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW505 _ (by decide +kernel)
theorem fourLeaf38_5 : Solved (shape4 fourS38 ![7,1,1,2]) := by
  apply symmetry (k := 43) (q := [(1,1),(15,2),(43,7)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW201 _ (by decide +kernel)
theorem fourLeaf38_6 : Solved (shape4 fourS38 ![7,2,1,1]) := by
  apply symmetry (k := 37) (q := [(1,1),(17,2),(37,7)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW215 _ (by decide +kernel)
theorem fourLeaf38_7 : Solved (shape4 fourS38 ![8,1,1,1]) := by
  apply symmetry (k := 43) (q := [(1,1),(15,1),(43,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW199 _ (by decide +kernel)
theorem fourB38 : Solves4 fourS38 fourR38 := by
  unfold fourR38
  apply solves4_add fourLeaf38_0
  apply solves4_add fourLeaf38_1
  apply solves4_add fourLeaf38_2
  apply solves4_add fourLeaf38_3
  apply solves4_add fourLeaf38_4
  apply solves4_add fourLeaf38_5
  apply solves4_add fourLeaf38_6
  apply solves4_add fourLeaf38_7
  exact solves4_nil _
theorem fourTest38 : tested4 fourR38 := by unfold tested4; decide +kernel
def fourS39 : FourNat := ![1,3,43,47]
def fourR39 : List FourNat := [![1,5,1,1],![1,1,1,5],![5,3,1,1],![6,1,1,4],![6,2,1,3],![7,1,1,2],![7,2,1,1],![8,1,1,1]]
theorem fourLeaf39_0 : Solved (shape4 fourS39 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 43 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf39_1 : Solved (shape4 fourS39 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 47 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf39_2 : Solved (shape4 fourS39 ![5,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(27,1),(43,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW991 _ (by decide +kernel)
theorem fourLeaf39_3 : Solved (shape4 fourS39 ![6,1,1,4]) := by
  apply symmetry (k := 43) (q := [(1,1),(27,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW295 _ (by decide +kernel)
theorem fourLeaf39_4 : Solved (shape4 fourS39 ![6,2,1,3]) := by
  apply symmetry (k := 43) (q := [(1,2),(27,3),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW655 _ (by decide +kernel)
theorem fourLeaf39_5 : Solved (shape4 fourS39 ![7,1,1,2]) := by
  apply symmetry (k := 43) (q := [(1,1),(27,2),(43,7)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW287 _ (by decide +kernel)
theorem fourLeaf39_6 : Solved (shape4 fourS39 ![7,2,1,1]) := by
  apply symmetry (k := 49) (q := [(1,1),(19,2),(49,7)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW238 _ (by decide +kernel)
theorem fourLeaf39_7 : Solved (shape4 fourS39 ![8,1,1,1]) := by
  apply symmetry (k := 49) (q := [(1,1),(19,1),(49,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW233 _ (by decide +kernel)
theorem fourB39 : Solves4 fourS39 fourR39 := by
  unfold fourR39
  apply solves4_add fourLeaf39_0
  apply solves4_add fourLeaf39_1
  apply solves4_add fourLeaf39_2
  apply solves4_add fourLeaf39_3
  apply solves4_add fourLeaf39_4
  apply solves4_add fourLeaf39_5
  apply solves4_add fourLeaf39_6
  apply solves4_add fourLeaf39_7
  exact solves4_nil _
theorem fourTest39 : tested4 fourR39 := by unfold tested4; decide +kernel
end H17Proof
