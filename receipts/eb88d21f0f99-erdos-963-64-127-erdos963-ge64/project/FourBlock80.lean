import FourRulesCore
import TripleRule
namespace H17Proof
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def fourS80 : FourNat := ![1,51,53,55]
def fourR80 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf80_0 : Solved (shape4 fourS80 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 51 1 53 55 (by decide +kernel))
  decide +kernel
theorem fourLeaf80_1 : Solved (shape4 fourS80 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 53 1 51 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf80_2 : Solved (shape4 fourS80 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 55 1 51 53 (by decide +kernel))
  decide +kernel
theorem fourB80 : Solves4 fourS80 fourR80 := by
  unfold fourR80
  apply solves4_add fourLeaf80_0
  apply solves4_add fourLeaf80_1
  apply solves4_add fourLeaf80_2
  exact solves4_nil _
theorem fourTest80 : tested4 fourR80 := by unfold tested4; decide +kernel
def fourS81 : FourNat := ![1,53,55,57]
def fourR81 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf81_0 : Solved (shape4 fourS81 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 53 1 55 57 (by decide +kernel))
  decide +kernel
theorem fourLeaf81_1 : Solved (shape4 fourS81 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 55 1 53 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf81_2 : Solved (shape4 fourS81 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 57 1 53 55 (by decide +kernel))
  decide +kernel
theorem fourB81 : Solves4 fourS81 fourR81 := by
  unfold fourR81
  apply solves4_add fourLeaf81_0
  apply solves4_add fourLeaf81_1
  apply solves4_add fourLeaf81_2
  exact solves4_nil _
theorem fourTest81 : tested4 fourR81 := by unfold tested4; decide +kernel
def fourS82 : FourNat := ![1,55,57,59]
def fourR82 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf82_0 : Solved (shape4 fourS82 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 55 1 57 59 (by decide +kernel))
  decide +kernel
theorem fourLeaf82_1 : Solved (shape4 fourS82 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 57 1 55 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf82_2 : Solved (shape4 fourS82 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 59 1 55 57 (by decide +kernel))
  decide +kernel
theorem fourB82 : Solves4 fourS82 fourR82 := by
  unfold fourR82
  apply solves4_add fourLeaf82_0
  apply solves4_add fourLeaf82_1
  apply solves4_add fourLeaf82_2
  exact solves4_nil _
theorem fourTest82 : tested4 fourR82 := by unfold tested4; decide +kernel
def fourS83 : FourNat := ![1,57,59,61]
def fourR83 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf83_0 : Solved (shape4 fourS83 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 57 1 59 61 (by decide +kernel))
  decide +kernel
theorem fourLeaf83_1 : Solved (shape4 fourS83 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 59 1 57 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf83_2 : Solved (shape4 fourS83 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 61 1 57 59 (by decide +kernel))
  decide +kernel
theorem fourB83 : Solves4 fourS83 fourR83 := by
  unfold fourR83
  apply solves4_add fourLeaf83_0
  apply solves4_add fourLeaf83_1
  apply solves4_add fourLeaf83_2
  exact solves4_nil _
theorem fourTest83 : tested4 fourR83 := by unfold tested4; decide +kernel
def fourS84 : FourNat := ![1,59,61,63]
def fourR84 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,5],![7,2,2,1],![8,1,1,1]]
theorem fourLeaf84_0 : Solved (shape4 fourS84 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 59 1 61 63 (by decide +kernel))
  decide +kernel
theorem fourLeaf84_1 : Solved (shape4 fourS84 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 61 1 59 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf84_2 : Solved (shape4 fourS84 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 63 1 59 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf84_3 : Solved (shape4 fourS84 ![7,2,2,1]) := by
  apply symmetry (k := 13) (q := [(1,2),(13,7),(25,2)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW490 _ (by decide +kernel)
theorem fourLeaf84_4 : Solved (shape4 fourS84 ![8,1,1,1]) := by
  apply symmetry (k := 13) (q := [(1,1),(13,8)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW197 _ (by decide +kernel)
theorem fourB84 : Solves4 fourS84 fourR84 := by
  unfold fourR84
  apply solves4_add fourLeaf84_0
  apply solves4_add fourLeaf84_1
  apply solves4_add fourLeaf84_2
  apply solves4_add fourLeaf84_3
  apply solves4_add fourLeaf84_4
  exact solves4_nil _
theorem fourTest84 : tested4 fourR84 := by unfold tested4; decide +kernel
end H17Proof
