import FourRulesCore
import TripleRule
namespace H17Proof
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def fourS40 : FourNat := ![1,3,45,47]
def fourR40 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,4,1],![1,3,4,4],![6,1,3,1],![8,3,2,1],![6,4,1,1]]
theorem fourLeaf40_0 : Solved (shape4 fourS40 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 45 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf40_1 : Solved (shape4 fourS40 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 45 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf40_2 : Solved (shape4 fourS40 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 47 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf40_3 : Solved (shape4 fourS40 ![1,4,4,1]) := by
  apply symmetry (k := 43) (q := [(1,4),(15,4),(27,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1054 _ (by decide +kernel)
theorem fourLeaf40_4 : Solved (shape4 fourS40 ![1,3,4,4]) := by
  apply symmetry (k := 43) (q := [(1,3),(15,4),(27,4),(43,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW908 _ (by decide +kernel)
theorem fourLeaf40_5 : Solved (shape4 fourS40 ![6,1,3,1]) := by
  apply symmetry (k := 37) (q := [(1,3),(17,1),(37,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW926 _ (by decide +kernel)
theorem fourLeaf40_6 : Solved (shape4 fourS40 ![8,3,2,1]) := by
  apply symmetry (k := 37) (q := [(1,2),(17,3),(37,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW531 _ (by decide +kernel)
theorem fourLeaf40_7 : Solved (shape4 fourS40 ![6,4,1,1]) := by
  apply symmetry (k := 37) (q := [(1,1),(17,4),(37,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW227 _ (by decide +kernel)
theorem fourB40 : Solves4 fourS40 fourR40 := by
  unfold fourR40
  apply solves4_add fourLeaf40_0
  apply solves4_add fourLeaf40_1
  apply solves4_add fourLeaf40_2
  apply solves4_add fourLeaf40_3
  apply solves4_add fourLeaf40_4
  apply solves4_add fourLeaf40_5
  apply solves4_add fourLeaf40_6
  apply solves4_add fourLeaf40_7
  exact solves4_nil _
theorem fourTest40 : tested4 fourR40 := by unfold tested4; decide +kernel
def fourS41 : FourNat := ![1,3,45,49]
def fourR41 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,1,4],![6,3,1,1],![6,1,4,1],![8,2,3,1]]
theorem fourLeaf41_0 : Solved (shape4 fourS41 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 45 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf41_1 : Solved (shape4 fourS41 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 45 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf41_2 : Solved (shape4 fourS41 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 49 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf41_3 : Solved (shape4 fourS41 ![1,4,1,4]) := by
  apply symmetry (k := 47) (q := [(1,4),(13,4),(47,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1052 _ (by decide +kernel)
theorem fourLeaf41_4 : Solved (shape4 fourS41 ![6,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(15,1),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW905 _ (by decide +kernel)
theorem fourLeaf41_5 : Solved (shape4 fourS41 ![6,1,4,1]) := by
  apply symmetry (k := 43) (q := [(1,1),(15,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW212 _ (by decide +kernel)
theorem fourLeaf41_6 : Solved (shape4 fourS41 ![8,2,3,1]) := by
  apply symmetry (k := 43) (q := [(1,2),(15,3),(43,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW507 _ (by decide +kernel)
theorem fourB41 : Solves4 fourS41 fourR41 := by
  unfold fourR41
  apply solves4_add fourLeaf41_0
  apply solves4_add fourLeaf41_1
  apply solves4_add fourLeaf41_2
  apply solves4_add fourLeaf41_3
  apply solves4_add fourLeaf41_4
  apply solves4_add fourLeaf41_5
  apply solves4_add fourLeaf41_6
  exact solves4_nil _
theorem fourTest41 : tested4 fourR41 := by unfold tested4; decide +kernel
def fourS42 : FourNat := ![1,3,47,49]
def fourR42 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,4,1,4],![6,3,1,1],![6,1,4,1],![8,2,3,1]]
theorem fourLeaf42_0 : Solved (shape4 fourS42 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 47 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf42_1 : Solved (shape4 fourS42 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 47 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf42_2 : Solved (shape4 fourS42 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 49 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf42_3 : Solved (shape4 fourS42 ![1,4,1,4]) := by
  apply symmetry (k := 47) (q := [(1,4),(13,4),(33,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1051 _ (by decide +kernel)
theorem fourLeaf42_4 : Solved (shape4 fourS42 ![6,3,1,1]) := by
  apply symmetry (k := 43) (q := [(1,3),(27,1),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW992 _ (by decide +kernel)
theorem fourLeaf42_5 : Solved (shape4 fourS42 ![6,1,4,1]) := by
  apply symmetry (k := 43) (q := [(1,1),(27,4),(43,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW295 _ (by decide +kernel)
theorem fourLeaf42_6 : Solved (shape4 fourS42 ![8,2,3,1]) := by
  apply symmetry (k := 43) (q := [(1,2),(27,3),(43,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW657 _ (by decide +kernel)
theorem fourB42 : Solves4 fourS42 fourR42 := by
  unfold fourR42
  apply solves4_add fourLeaf42_0
  apply solves4_add fourLeaf42_1
  apply solves4_add fourLeaf42_2
  apply solves4_add fourLeaf42_3
  apply solves4_add fourLeaf42_4
  apply solves4_add fourLeaf42_5
  apply solves4_add fourLeaf42_6
  exact solves4_nil _
theorem fourTest42 : tested4 fourR42 := by unfold tested4; decide +kernel
def fourS43 : FourNat := ![1,3,47,51]
def fourR43 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![5,1,1,4],![6,1,1,3],![7,1,1,2],![8,1,1,1]]
theorem fourLeaf43_0 : Solved (shape4 fourS43 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 47 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf43_1 : Solved (shape4 fourS43 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 47 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf43_2 : Solved (shape4 fourS43 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 51 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf43_3 : Solved (shape4 fourS43 ![5,1,1,4]) := by
  apply symmetry (k := 5) (q := [(1,4),(5,5),(15,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1032 _ (by decide +kernel)
theorem fourLeaf43_4 : Solved (shape4 fourS43 ![6,1,1,3]) := by
  apply symmetry (k := 5) (q := [(1,3),(5,6),(15,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW779 _ (by decide +kernel)
theorem fourLeaf43_5 : Solved (shape4 fourS43 ![7,1,1,2]) := by
  apply symmetry (k := 5) (q := [(1,2),(5,7),(15,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW378 _ (by decide +kernel)
theorem fourLeaf43_6 : Solved (shape4 fourS43 ![8,1,1,1]) := by
  apply symmetry (k := 5) (q := [(1,1),(5,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW148 _ (by decide +kernel)
theorem fourB43 : Solves4 fourS43 fourR43 := by
  unfold fourR43
  apply solves4_add fourLeaf43_0
  apply solves4_add fourLeaf43_1
  apply solves4_add fourLeaf43_2
  apply solves4_add fourLeaf43_3
  apply solves4_add fourLeaf43_4
  apply solves4_add fourLeaf43_5
  apply solves4_add fourLeaf43_6
  exact solves4_nil _
theorem fourTest43 : tested4 fourR43 := by unfold tested4; decide +kernel
def fourS44 : FourNat := ![1,3,49,51]
def fourR44 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![5,1,4,4],![1,4,3,4],![6,1,1,3],![7,1,2,2],![8,1,1,1]]
theorem fourLeaf44_0 : Solved (shape4 fourS44 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 49 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf44_1 : Solved (shape4 fourS44 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 49 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf44_2 : Solved (shape4 fourS44 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 51 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf44_3 : Solved (shape4 fourS44 ![5,1,4,4]) := by
  apply symmetry (k := 5) (q := [(1,4),(5,5),(11,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1031 _ (by decide +kernel)
theorem fourLeaf44_4 : Solved (shape4 fourS44 ![1,4,3,4]) := by
  apply symmetry (k := 47) (q := [(1,3),(13,4),(35,4),(47,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW890 _ (by decide +kernel)
theorem fourLeaf44_5 : Solved (shape4 fourS44 ![6,1,1,3]) := by
  apply symmetry (k := 5) (q := [(1,3),(5,6),(15,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW779 _ (by decide +kernel)
theorem fourLeaf44_6 : Solved (shape4 fourS44 ![7,1,2,2]) := by
  apply symmetry (k := 5) (q := [(1,2),(5,7),(11,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW377 _ (by decide +kernel)
theorem fourLeaf44_7 : Solved (shape4 fourS44 ![8,1,1,1]) := by
  apply symmetry (k := 5) (q := [(1,1),(5,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW148 _ (by decide +kernel)
theorem fourB44 : Solves4 fourS44 fourR44 := by
  unfold fourR44
  apply solves4_add fourLeaf44_0
  apply solves4_add fourLeaf44_1
  apply solves4_add fourLeaf44_2
  apply solves4_add fourLeaf44_3
  apply solves4_add fourLeaf44_4
  apply solves4_add fourLeaf44_5
  apply solves4_add fourLeaf44_6
  apply solves4_add fourLeaf44_7
  exact solves4_nil _
theorem fourTest44 : tested4 fourR44 := by unfold tested4; decide +kernel
def fourS45 : FourNat := ![1,3,49,53]
def fourR45 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![1,1,4,4],![6,1,3,1],![8,3,2,1],![6,4,1,1]]
theorem fourLeaf45_0 : Solved (shape4 fourS45 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 49 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf45_1 : Solved (shape4 fourS45 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 49 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf45_2 : Solved (shape4 fourS45 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 53 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf45_3 : Solved (shape4 fourS45 ![1,1,4,4]) := by
  apply symmetry (k := 29) (q := [(1,4),(13,4),(29,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1050 _ (by decide +kernel)
theorem fourLeaf45_4 : Solved (shape4 fourS45 ![6,1,3,1]) := by
  apply symmetry (k := 47) (q := [(1,3),(13,1),(47,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW892 _ (by decide +kernel)
theorem fourLeaf45_5 : Solved (shape4 fourS45 ![8,3,2,1]) := by
  apply symmetry (k := 47) (q := [(1,2),(13,3),(47,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW472 _ (by decide +kernel)
theorem fourLeaf45_6 : Solved (shape4 fourS45 ![6,4,1,1]) := by
  apply symmetry (k := 47) (q := [(1,1),(13,4),(47,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW195 _ (by decide +kernel)
theorem fourB45 : Solves4 fourS45 fourR45 := by
  unfold fourR45
  apply solves4_add fourLeaf45_0
  apply solves4_add fourLeaf45_1
  apply solves4_add fourLeaf45_2
  apply solves4_add fourLeaf45_3
  apply solves4_add fourLeaf45_4
  apply solves4_add fourLeaf45_5
  apply solves4_add fourLeaf45_6
  exact solves4_nil _
theorem fourTest45 : tested4 fourR45 := by unfold tested4; decide +kernel
def fourS46 : FourNat := ![1,3,51,53]
def fourR46 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![5,1,4,4],![6,1,3,1],![7,1,2,2],![8,1,1,1]]
theorem fourLeaf46_0 : Solved (shape4 fourS46 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 51 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf46_1 : Solved (shape4 fourS46 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 51 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf46_2 : Solved (shape4 fourS46 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 53 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf46_3 : Solved (shape4 fourS46 ![5,1,4,4]) := by
  apply symmetry (k := 5) (q := [(1,4),(5,5),(9,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1030 _ (by decide +kernel)
theorem fourLeaf46_4 : Solved (shape4 fourS46 ![6,1,3,1]) := by
  apply symmetry (k := 5) (q := [(1,3),(5,6),(15,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW779 _ (by decide +kernel)
theorem fourLeaf46_5 : Solved (shape4 fourS46 ![7,1,2,2]) := by
  apply symmetry (k := 5) (q := [(1,2),(5,7),(9,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW376 _ (by decide +kernel)
theorem fourLeaf46_6 : Solved (shape4 fourS46 ![8,1,1,1]) := by
  apply symmetry (k := 5) (q := [(1,1),(5,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW148 _ (by decide +kernel)
theorem fourB46 : Solves4 fourS46 fourR46 := by
  unfold fourR46
  apply solves4_add fourLeaf46_0
  apply solves4_add fourLeaf46_1
  apply solves4_add fourLeaf46_2
  apply solves4_add fourLeaf46_3
  apply solves4_add fourLeaf46_4
  apply solves4_add fourLeaf46_5
  apply solves4_add fourLeaf46_6
  exact solves4_nil _
theorem fourTest46 : tested4 fourR46 := by unfold tested4; decide +kernel
def fourS47 : FourNat := ![1,3,51,55]
def fourR47 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![5,1,4,1],![6,1,3,1],![7,1,2,1],![8,1,1,1]]
theorem fourLeaf47_0 : Solved (shape4 fourS47 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 51 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf47_1 : Solved (shape4 fourS47 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 51 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf47_2 : Solved (shape4 fourS47 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 55 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf47_3 : Solved (shape4 fourS47 ![5,1,4,1]) := by
  apply symmetry (k := 5) (q := [(1,4),(5,5),(15,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1032 _ (by decide +kernel)
theorem fourLeaf47_4 : Solved (shape4 fourS47 ![6,1,3,1]) := by
  apply symmetry (k := 5) (q := [(1,3),(5,6),(15,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW779 _ (by decide +kernel)
theorem fourLeaf47_5 : Solved (shape4 fourS47 ![7,1,2,1]) := by
  apply symmetry (k := 5) (q := [(1,2),(5,7),(15,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW378 _ (by decide +kernel)
theorem fourLeaf47_6 : Solved (shape4 fourS47 ![8,1,1,1]) := by
  apply symmetry (k := 5) (q := [(1,1),(5,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW148 _ (by decide +kernel)
theorem fourB47 : Solves4 fourS47 fourR47 := by
  unfold fourR47
  apply solves4_add fourLeaf47_0
  apply solves4_add fourLeaf47_1
  apply solves4_add fourLeaf47_2
  apply solves4_add fourLeaf47_3
  apply solves4_add fourLeaf47_4
  apply solves4_add fourLeaf47_5
  apply solves4_add fourLeaf47_6
  exact solves4_nil _
theorem fourTest47 : tested4 fourR47 := by unfold tested4; decide +kernel
def fourS48 : FourNat := ![1,3,53,55]
def fourR48 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![5,1,4,4],![6,1,3,1],![7,1,2,1],![8,1,1,1]]
theorem fourLeaf48_0 : Solved (shape4 fourS48 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 53 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf48_1 : Solved (shape4 fourS48 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 53 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf48_2 : Solved (shape4 fourS48 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 55 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf48_3 : Solved (shape4 fourS48 ![5,1,4,4]) := by
  apply symmetry (k := 7) (q := [(1,4),(7,5),(13,4)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1037 _ (by decide +kernel)
theorem fourLeaf48_4 : Solved (shape4 fourS48 ![6,1,3,1]) := by
  apply symmetry (k := 29) (q := [(1,3),(29,6),(41,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1000 _ (by decide +kernel)
theorem fourLeaf48_5 : Solved (shape4 fourS48 ![7,1,2,1]) := by
  apply symmetry (k := 29) (q := [(1,2),(29,7),(41,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW678 _ (by decide +kernel)
theorem fourLeaf48_6 : Solved (shape4 fourS48 ![8,1,1,1]) := by
  apply symmetry (k := 29) (q := [(1,1),(29,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW28 _ (by decide +kernel)
theorem fourB48 : Solves4 fourS48 fourR48 := by
  unfold fourR48
  apply solves4_add fourLeaf48_0
  apply solves4_add fourLeaf48_1
  apply solves4_add fourLeaf48_2
  apply solves4_add fourLeaf48_3
  apply solves4_add fourLeaf48_4
  apply solves4_add fourLeaf48_5
  apply solves4_add fourLeaf48_6
  exact solves4_nil _
theorem fourTest48 : tested4 fourR48 := by unfold tested4; decide +kernel
def fourS49 : FourNat := ![1,3,53,57]
def fourR49 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,5],![5,1,1,4],![6,1,1,3],![7,1,1,2],![8,1,1,1]]
theorem fourLeaf49_0 : Solved (shape4 fourS49 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 3 1 53 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf49_1 : Solved (shape4 fourS49 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 53 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf49_2 : Solved (shape4 fourS49 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 57 1 3 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf49_3 : Solved (shape4 fourS49 ![5,1,1,4]) := by
  apply symmetry (k := 9) (q := [(1,4),(9,5),(27,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW1044 _ (by decide +kernel)
theorem fourLeaf49_4 : Solved (shape4 fourS49 ![6,1,1,3]) := by
  apply symmetry (k := 9) (q := [(1,3),(9,6),(27,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW829 _ (by decide +kernel)
theorem fourLeaf49_5 : Solved (shape4 fourS49 ![7,1,1,2]) := by
  apply symmetry (k := 9) (q := [(1,2),(9,7),(27,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW417 _ (by decide +kernel)
theorem fourLeaf49_6 : Solved (shape4 fourS49 ![8,1,1,1]) := by
  apply symmetry (k := 9) (q := [(1,1),(9,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW160 _ (by decide +kernel)
theorem fourB49 : Solves4 fourS49 fourR49 := by
  unfold fourR49
  apply solves4_add fourLeaf49_0
  apply solves4_add fourLeaf49_1
  apply solves4_add fourLeaf49_2
  apply solves4_add fourLeaf49_3
  apply solves4_add fourLeaf49_4
  apply solves4_add fourLeaf49_5
  apply solves4_add fourLeaf49_6
  exact solves4_nil _
theorem fourTest49 : tested4 fourR49 := by unfold tested4; decide +kernel
end H17Proof
