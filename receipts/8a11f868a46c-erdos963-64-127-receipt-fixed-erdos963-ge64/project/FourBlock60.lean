import FourRulesCore
import TripleRule
namespace H17Proof
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def fourS60 : FourNat := ![1,11,13,15]
def fourR60 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf60_0 : Solved (shape4 fourS60 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 11 1 13 15 (by decide +kernel))
  decide +kernel
theorem fourLeaf60_1 : Solved (shape4 fourS60 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 13 1 11 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf60_2 : Solved (shape4 fourS60 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 15 1 11 13 (by decide +kernel))
  decide +kernel
theorem fourB60 : Solves4 fourS60 fourR60 := by
  unfold fourR60
  apply solves4_add fourLeaf60_0
  apply solves4_add fourLeaf60_1
  apply solves4_add fourLeaf60_2
  exact solves4_nil _
theorem fourTest60 : tested4 fourR60 := by unfold tested4; decide +kernel
def fourS61 : FourNat := ![1,13,15,17]
def fourR61 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf61_0 : Solved (shape4 fourS61 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 13 1 15 17 (by decide +kernel))
  decide +kernel
theorem fourLeaf61_1 : Solved (shape4 fourS61 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 15 1 13 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf61_2 : Solved (shape4 fourS61 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 17 1 13 15 (by decide +kernel))
  decide +kernel
theorem fourB61 : Solves4 fourS61 fourR61 := by
  unfold fourR61
  apply solves4_add fourLeaf61_0
  apply solves4_add fourLeaf61_1
  apply solves4_add fourLeaf61_2
  exact solves4_nil _
theorem fourTest61 : tested4 fourR61 := by unfold tested4; decide +kernel
def fourS62 : FourNat := ![1,15,17,19]
def fourR62 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf62_0 : Solved (shape4 fourS62 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 15 1 17 19 (by decide +kernel))
  decide +kernel
theorem fourLeaf62_1 : Solved (shape4 fourS62 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 17 1 15 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf62_2 : Solved (shape4 fourS62 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 19 1 15 17 (by decide +kernel))
  decide +kernel
theorem fourB62 : Solves4 fourS62 fourR62 := by
  unfold fourR62
  apply solves4_add fourLeaf62_0
  apply solves4_add fourLeaf62_1
  apply solves4_add fourLeaf62_2
  exact solves4_nil _
theorem fourTest62 : tested4 fourR62 := by unfold tested4; decide +kernel
def fourS63 : FourNat := ![1,17,19,21]
def fourR63 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf63_0 : Solved (shape4 fourS63 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 17 1 19 21 (by decide +kernel))
  decide +kernel
theorem fourLeaf63_1 : Solved (shape4 fourS63 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 19 1 17 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf63_2 : Solved (shape4 fourS63 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 21 1 17 19 (by decide +kernel))
  decide +kernel
theorem fourB63 : Solves4 fourS63 fourR63 := by
  unfold fourR63
  apply solves4_add fourLeaf63_0
  apply solves4_add fourLeaf63_1
  apply solves4_add fourLeaf63_2
  exact solves4_nil _
theorem fourTest63 : tested4 fourR63 := by unfold tested4; decide +kernel
def fourS64 : FourNat := ![1,19,21,23]
def fourR64 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf64_0 : Solved (shape4 fourS64 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 19 1 21 23 (by decide +kernel))
  decide +kernel
theorem fourLeaf64_1 : Solved (shape4 fourS64 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 21 1 19 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf64_2 : Solved (shape4 fourS64 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 23 1 19 21 (by decide +kernel))
  decide +kernel
theorem fourB64 : Solves4 fourS64 fourR64 := by
  unfold fourR64
  apply solves4_add fourLeaf64_0
  apply solves4_add fourLeaf64_1
  apply solves4_add fourLeaf64_2
  exact solves4_nil _
theorem fourTest64 : tested4 fourR64 := by unfold tested4; decide +kernel
def fourS65 : FourNat := ![1,21,23,25]
def fourR65 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf65_0 : Solved (shape4 fourS65 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 21 1 23 25 (by decide +kernel))
  decide +kernel
theorem fourLeaf65_1 : Solved (shape4 fourS65 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 23 1 21 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf65_2 : Solved (shape4 fourS65 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 25 1 21 23 (by decide +kernel))
  decide +kernel
theorem fourB65 : Solves4 fourS65 fourR65 := by
  unfold fourR65
  apply solves4_add fourLeaf65_0
  apply solves4_add fourLeaf65_1
  apply solves4_add fourLeaf65_2
  exact solves4_nil _
theorem fourTest65 : tested4 fourR65 := by unfold tested4; decide +kernel
def fourS66 : FourNat := ![1,23,25,27]
def fourR66 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,5],![1,2,1,3],![6,1,1,4]]
theorem fourLeaf66_0 : Solved (shape4 fourS66 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 23 1 25 27 (by decide +kernel))
  decide +kernel
theorem fourLeaf66_1 : Solved (shape4 fourS66 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 25 1 23 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf66_2 : Solved (shape4 fourS66 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 27 1 23 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf66_3 : Solved (shape4 fourS66 ![1,2,1,3]) := by
  apply solveProfile (twoPairRule 27 23 1 25 (by decide +kernel))
  decide +kernel
theorem fourLeaf66_4 : Solved (shape4 fourS66 ![6,1,1,4]) := by
  apply symmetry (k := 39) (q := [(1,1),(29,4),(39,6)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW305 _ (by decide +kernel)
theorem fourB66 : Solves4 fourS66 fourR66 := by
  unfold fourR66
  apply solves4_add fourLeaf66_0
  apply solves4_add fourLeaf66_1
  apply solves4_add fourLeaf66_2
  apply solves4_add fourLeaf66_3
  apply solves4_add fourLeaf66_4
  exact solves4_nil _
theorem fourTest66 : tested4 fourR66 := by unfold tested4; decide +kernel
def fourS67 : FourNat := ![1,25,27,29]
def fourR67 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf67_0 : Solved (shape4 fourS67 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 25 1 27 29 (by decide +kernel))
  decide +kernel
theorem fourLeaf67_1 : Solved (shape4 fourS67 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 27 1 25 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf67_2 : Solved (shape4 fourS67 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 29 1 25 27 (by decide +kernel))
  decide +kernel
theorem fourB67 : Solves4 fourS67 fourR67 := by
  unfold fourR67
  apply solves4_add fourLeaf67_0
  apply solves4_add fourLeaf67_1
  apply solves4_add fourLeaf67_2
  exact solves4_nil _
theorem fourTest67 : tested4 fourR67 := by unfold tested4; decide +kernel
def fourS68 : FourNat := ![1,27,29,31]
def fourR68 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,3]]
theorem fourLeaf68_0 : Solved (shape4 fourS68 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 27 1 29 31 (by decide +kernel))
  decide +kernel
theorem fourLeaf68_1 : Solved (shape4 fourS68 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 29 1 27 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf68_2 : Solved (shape4 fourS68 ![1,1,1,3]) := by
  apply solveProfile (tripleRule 31 1 27 29 (by decide +kernel))
  decide +kernel
theorem fourB68 : Solves4 fourS68 fourR68 := by
  unfold fourR68
  apply solves4_add fourLeaf68_0
  apply solves4_add fourLeaf68_1
  apply solves4_add fourLeaf68_2
  exact solves4_nil _
theorem fourTest68 : tested4 fourR68 := by unfold tested4; decide +kernel
def fourS69 : FourNat := ![1,29,31,33]
def fourR69 : List FourNat := [![1,3,1,1],![1,1,5,1],![1,1,1,5],![1,2,1,3],![1,1,4,2]]
theorem fourLeaf69_0 : Solved (shape4 fourS69 ![1,3,1,1]) := by
  apply solveProfile (tripleRule 29 1 31 33 (by decide +kernel))
  decide +kernel
theorem fourLeaf69_1 : Solved (shape4 fourS69 ![1,1,5,1]) := by
  apply solveProfile (fourOK_sound 31 1 29 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf69_2 : Solved (shape4 fourS69 ![1,1,1,5]) := by
  apply solveProfile (fourOK_sound 33 1 31 (pass411_sound _ _ _ (by decide +kernel)))
  decide +kernel
theorem fourLeaf69_3 : Solved (shape4 fourS69 ![1,2,1,3]) := by
  apply solveProfile (twoPairRule 33 29 1 31 (by decide +kernel))
  decide +kernel
theorem fourLeaf69_4 : Solved (shape4 fourS69 ![1,1,4,2]) := by
  apply symmetry (k := 53) (q := [(1,1),(21,4),(43,2),(53,1)])
  · unfold Transforms MapsClass shape4
    decide +kernel
  exact solveProfile lowW264 _ (by decide +kernel)
theorem fourB69 : Solves4 fourS69 fourR69 := by
  unfold fourR69
  apply solves4_add fourLeaf69_0
  apply solves4_add fourLeaf69_1
  apply solves4_add fourLeaf69_2
  apply solves4_add fourLeaf69_3
  apply solves4_add fourLeaf69_4
  exact solves4_nil _
theorem fourTest69 : tested4 fourR69 := by unfold tested4; decide +kernel
end H17Proof
