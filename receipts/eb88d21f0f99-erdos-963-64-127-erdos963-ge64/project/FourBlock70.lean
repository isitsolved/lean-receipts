import FourRulesCore
import TripleRule
namespace H17Proof
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def fourS70 : FourNat := ![1,31,33,35]
def fourR70 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,3],![1,3,1,2],![8,1,1,1]]
theorem fourLeaf70_0 : Solved (shape4 fourS70 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 31 1 33 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf70_1 : Solved (shape4 fourS70 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 33 1 31 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf70_2 : Solved (shape4 fourS70 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 35 1 31 33 (by decide +kernel))
  decide +kernel
theorem fourLeaf70_3 : Solved (shape4 fourS70 ![1,3,1,2]) := by
  apply solveProfile (twoPairRule 31 35 1 33 (by decide +kernel))
  decide +kernel
theorem fourLeaf70_4 : Solved (shape4 fourS70 ![8,1,1,1]) := by
  apply symmetry (k := 11) (q := [(1,1),(11,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW16 _ (by decide +kernel)
theorem fourB70 : Solves4 fourS70 fourR70 := by
  unfold fourR70
  apply solves4_add fourLeaf70_0
  apply solves4_add fourLeaf70_1
  apply solves4_add fourLeaf70_2
  apply solves4_add fourLeaf70_3
  apply solves4_add fourLeaf70_4
  exact solves4_nil _
theorem fourTest70 : tested4 fourR70 := by unfold tested4; decide +kernel
def fourS71 : FourNat := ![1,33,35,37]
def fourR71 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf71_0 : Solved (shape4 fourS71 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 33 1 35 37 (by decide +kernel))
  decide +kernel
theorem fourLeaf71_1 : Solved (shape4 fourS71 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 35 1 33 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf71_2 : Solved (shape4 fourS71 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 37 1 33 35 (by decide +kernel))
  decide +kernel
theorem fourB71 : Solves4 fourS71 fourR71 := by
  unfold fourR71
  apply solves4_add fourLeaf71_0
  apply solves4_add fourLeaf71_1
  apply solves4_add fourLeaf71_2
  exact solves4_nil _
theorem fourTest71 : tested4 fourR71 := by unfold tested4; decide +kernel
def fourS72 : FourNat := ![1,35,37,39]
def fourR72 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf72_0 : Solved (shape4 fourS72 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 35 1 37 39 (by decide +kernel))
  decide +kernel
theorem fourLeaf72_1 : Solved (shape4 fourS72 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 37 1 35 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf72_2 : Solved (shape4 fourS72 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 39 1 35 37 (by decide +kernel))
  decide +kernel
theorem fourB72 : Solves4 fourS72 fourR72 := by
  unfold fourR72
  apply solves4_add fourLeaf72_0
  apply solves4_add fourLeaf72_1
  apply solves4_add fourLeaf72_2
  exact solves4_nil _
theorem fourTest72 : tested4 fourR72 := by unfold tested4; decide +kernel
def fourS73 : FourNat := ![1,37,39,41]
def fourR73 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf73_0 : Solved (shape4 fourS73 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 37 1 39 41 (by decide +kernel))
  decide +kernel
theorem fourLeaf73_1 : Solved (shape4 fourS73 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 39 1 37 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf73_2 : Solved (shape4 fourS73 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 41 1 37 39 (by decide +kernel))
  decide +kernel
theorem fourB73 : Solves4 fourS73 fourR73 := by
  unfold fourR73
  apply solves4_add fourLeaf73_0
  apply solves4_add fourLeaf73_1
  apply solves4_add fourLeaf73_2
  exact solves4_nil _
theorem fourTest73 : tested4 fourR73 := by unfold tested4; decide +kernel
def fourS74 : FourNat := ![1,39,41,43]
def fourR74 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,5],![7,2,1,1],![8,1,1,1]]
theorem fourLeaf74_0 : Solved (shape4 fourS74 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 39 1 41 43 (by decide +kernel))
  decide +kernel
theorem fourLeaf74_1 : Solved (shape4 fourS74 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 41 1 39 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf74_2 : Solved (shape4 fourS74 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 43 39 41 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf74_3 : Solved (shape4 fourS74 ![7,2,1,1]) := by
  apply symmetry (k := 23) (q := [(1,2),(23,7),(35,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW42 _ (by decide +kernel)
theorem fourLeaf74_4 : Solved (shape4 fourS74 ![8,1,1,1]) := by
  apply symmetry (k := 23) (q := [(1,1),(23,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW19 _ (by decide +kernel)
theorem fourB74 : Solves4 fourS74 fourR74 := by
  unfold fourR74
  apply solves4_add fourLeaf74_0
  apply solves4_add fourLeaf74_1
  apply solves4_add fourLeaf74_2
  apply solves4_add fourLeaf74_3
  apply solves4_add fourLeaf74_4
  exact solves4_nil _
theorem fourTest74 : tested4 fourR74 := by unfold tested4; decide +kernel
def fourS75 : FourNat := ![1,41,43,45]
def fourR75 : List FourNat := [![1,5,1,1],![1,1,1,5],![5,1,1,3],![6,3,3,2],![5,4,3,1],![7,1,1,1]]
theorem fourLeaf75_0 : Solved (shape4 fourS75 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 41 1 43 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf75_1 : Solved (shape4 fourS75 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 45 1 41 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf75_2 : Solved (shape4 fourS75 ![5,1,1,3]) := by
  apply symmetry (k := 37) (q := [(1,3),(19,1),(37,5)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW934 _ (by decide +kernel)
theorem fourLeaf75_3 : Solved (shape4 fourS75 ![6,3,3,2]) := by
  apply symmetry (k := 37) (q := [(1,2),(19,3),(37,6),(55,3)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW566 _ (by decide +kernel)
theorem fourLeaf75_4 : Solved (shape4 fourS75 ![5,4,3,1]) := by
  apply symmetry (k := 37) (q := [(1,1),(19,4),(37,5),(55,3)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW254 _ (by decide +kernel)
theorem fourLeaf75_5 : Solved (shape4 fourS75 ![7,1,1,1]) := by
  apply symmetry (k := 25) (q := [(1,1),(25,7),(27,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW285 _ (by decide +kernel)
theorem fourB75 : Solves4 fourS75 fourR75 := by
  unfold fourR75
  apply solves4_add fourLeaf75_0
  apply solves4_add fourLeaf75_1
  apply solves4_add fourLeaf75_2
  apply solves4_add fourLeaf75_3
  apply solves4_add fourLeaf75_4
  apply solves4_add fourLeaf75_5
  exact solves4_nil _
theorem fourTest75 : tested4 fourR75 := by unfold tested4; decide +kernel
def fourS76 : FourNat := ![1,43,45,47]
def fourR76 : List FourNat := [![1,5,1,1],![1,1,5,1],![1,1,1,3],![1,3,1,2],![7,1,4,1]]
theorem fourLeaf76_0 : Solved (shape4 fourS76 ![1,5,1,1]) := by
  apply solveProfile (fourOK_sound 43 45 47 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf76_1 : Solved (shape4 fourS76 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 45 1 43 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf76_2 : Solved (shape4 fourS76 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 47 1 43 45 (by decide +kernel))
  decide +kernel
theorem fourLeaf76_3 : Solved (shape4 fourS76 ![1,3,1,2]) := by
  apply solveProfile (twoPairRule 43 47 1 45 (by decide +kernel))
  decide +kernel
theorem fourLeaf76_4 : Solved (shape4 fourS76 ![7,1,4,1]) := by
  apply symmetry (k := 49) (q := [(1,1),(29,4),(49,7)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW309 _ (by decide +kernel)
theorem fourB76 : Solves4 fourS76 fourR76 := by
  unfold fourR76
  apply solves4_add fourLeaf76_0
  apply solves4_add fourLeaf76_1
  apply solves4_add fourLeaf76_2
  apply solves4_add fourLeaf76_3
  apply solves4_add fourLeaf76_4
  exact solves4_nil _
theorem fourTest76 : tested4 fourR76 := by unfold tested4; decide +kernel
def fourS77 : FourNat := ![1,45,47,49]
def fourR77 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf77_0 : Solved (shape4 fourS77 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 45 1 47 49 (by decide +kernel))
  decide +kernel
theorem fourLeaf77_1 : Solved (shape4 fourS77 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 47 1 45 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf77_2 : Solved (shape4 fourS77 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 49 1 45 47 (by decide +kernel))
  decide +kernel
theorem fourB77 : Solves4 fourS77 fourR77 := by
  unfold fourR77
  apply solves4_add fourLeaf77_0
  apply solves4_add fourLeaf77_1
  apply solves4_add fourLeaf77_2
  exact solves4_nil _
theorem fourTest77 : tested4 fourR77 := by unfold tested4; decide +kernel
def fourS78 : FourNat := ![1,47,49,51]
def fourR78 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf78_0 : Solved (shape4 fourS78 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 47 1 49 51 (by decide +kernel))
  decide +kernel
theorem fourLeaf78_1 : Solved (shape4 fourS78 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 49 1 47 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf78_2 : Solved (shape4 fourS78 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 51 1 47 49 (by decide +kernel))
  decide +kernel
theorem fourB78 : Solves4 fourS78 fourR78 := by
  unfold fourR78
  apply solves4_add fourLeaf78_0
  apply solves4_add fourLeaf78_1
  apply solves4_add fourLeaf78_2
  exact solves4_nil _
theorem fourTest78 : tested4 fourR78 := by unfold tested4; decide +kernel
def fourS79 : FourNat := ![1,49,51,53]
def fourR79 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf79_0 : Solved (shape4 fourS79 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 49 1 51 53 (by decide +kernel))
  decide +kernel
theorem fourLeaf79_1 : Solved (shape4 fourS79 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 51 1 49 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf79_2 : Solved (shape4 fourS79 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 53 1 49 51 (by decide +kernel))
  decide +kernel
theorem fourB79 : Solves4 fourS79 fourR79 := by
  unfold fourR79
  apply solves4_add fourLeaf79_0
  apply solves4_add fourLeaf79_1
  apply solves4_add fourLeaf79_2
  exact solves4_nil _
theorem fourTest79 : tested4 fourR79 := by unfold tested4; decide +kernel
end H17Proof
