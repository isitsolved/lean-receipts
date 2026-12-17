import Heavy
import Symmetry
import NatCheck
import LowCoeff
namespace H17Proof
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem heavyRow0 : Solved [(1,9),(3,0),(5,8)] := by
  apply symmetry (k := 51) (q := [(1,8),(51,9)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,1,1,1,51]) (e := ![7,6,5,4,3,0])
  · apply useNat (L := [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![1,0,0,-1,0,0],![1,0,0,0,-1,0],![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,1,-1,-1,0,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,1,-1,0,-1,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,1,0,-1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,1,-1,-1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC11]; decide
  · decide +kernel
theorem heavyRow1 : Solved [(1,9),(3,1),(5,7)] := by
  apply symmetry (k := 1) (q := [(1,1),(3,1),(5,5)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,3,5,5,5,5]) (e := ![0,0,4,3,2,0])
  · apply useNat (L := [![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [← fast_eq]; decide +kernel
  · decide +kernel
theorem heavyRow2 : Solved [(1,9),(3,2),(5,6)] := by
  apply symmetry (k := 1) (q := [(1,1),(3,1),(5,5)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,3,5,5,5,5]) (e := ![0,0,4,3,2,0])
  · apply useNat (L := [![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [← fast_eq]; decide +kernel
  · decide +kernel
theorem heavyRow3 : Solved [(1,9),(3,3),(5,5)] := by
  apply symmetry (k := 1) (q := [(1,1),(3,1),(5,5)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,3,5,5,5,5]) (e := ![0,0,4,3,2,0])
  · apply useNat (L := [![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [← fast_eq]; decide +kernel
  · decide +kernel
theorem heavyRow4 : Solved [(1,9),(3,4),(5,4)] := by
  apply symmetry (k := 51) (q := [(1,4),(25,4),(51,9)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,1,25,25,51]) (e := ![2,3,1,3,2,5])
  · apply useNat (L := [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![1,0,0,1,1,-1],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,0,1,1,-1],![0,0,1,1,1,-1],![1,1,-1,1,1,-1],![1,-1,1,1,1,-1],![1,-1,-1,-1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC68]; decide
  · decide +kernel
theorem heavyRow5 : Solved [(1,9),(3,5),(5,3)] := by
  apply symmetry (k := 51) (q := [(1,3),(25,5),(51,9)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,1,25,25,51]) (e := ![2,1,0,4,3,6])
  · apply useNat (L := [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![1,0,0,1,1,-1],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,0,1,1,-1],![0,0,1,1,1,-1],![1,1,-1,1,1,-1],![1,-1,1,1,1,-1],![1,-1,-1,-1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC53]; decide
  · decide +kernel
theorem heavyRow6 : Solved [(1,9),(3,6),(5,2)] := by
  apply symmetry (k := 51) (q := [(1,2),(25,6),(51,9)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,25,25,25,51]) (e := ![1,0,5,4,3,4])
  · apply useNat (L := [![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,1,1,0,-1],![1,0,1,0,1,-1],![1,0,0,1,1,-1],![0,1,1,1,0,-1],![0,1,1,0,1,-1],![0,1,0,1,1,-1],![1,1,1,1,1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC33]; decide
  · decide +kernel
theorem heavyRow7 : Solved [(1,9),(3,7),(5,1)] := by
  apply symmetry (k := 51) (q := [(1,1),(25,7),(51,9)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,25,25,25,25,51]) (e := ![0,6,5,4,3,1])
  · apply useNat (L := [![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,1,1,0,0,-1],![1,1,0,1,0,-1],![1,1,0,0,1,-1],![1,0,1,1,0,-1],![1,0,1,0,1,-1],![1,0,0,1,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![1,1,1,1,-1,-1],![1,1,1,-1,1,-1],![1,1,-1,1,1,-1],![1,-1,1,1,1,-1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC19]; decide
  · decide +kernel
theorem heavyRow8 : Solved [(1,9),(3,8),(5,0)] := by
  apply symmetry (k := 43) (q := [(1,8),(43,9)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,1,1,1,43]) (e := ![7,6,5,4,3,0])
  · apply useNat (L := [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![1,0,0,-1,0,0],![1,0,0,0,-1,0],![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,1,-1,-1,0,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,1,-1,0,-1,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,1,0,-1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,1,-1,-1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC11]; decide
  · decide +kernel
theorem heavyRow9 : Solved [(1,10),(3,0),(5,7)] := by
  apply symmetry (k := 51) (q := [(1,7),(51,10)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,1,1,51,51]) (e := ![5,6,4,2,9,2])
  · apply useNat (L := [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![1,0,0,-1,0,0],![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,0,1,-1,0,0],![0,0,0,0,1,-1],![1,1,-1,-1,0,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,-1,0,1,-1],![1,0,-1,0,-1,1],![1,0,0,-1,1,-1],![1,0,0,-1,-1,1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,1,-1,-1,1,-1],![1,1,-1,-1,-1,1],![1,-1,1,-1,1,-1],![1,-1,1,-1,-1,1],![1,-1,-1,1,1,-1],![1,-1,-1,1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC10]; decide
  · decide +kernel
theorem heavyRow10 : Solved [(1,10),(3,1),(5,6)] := by
  apply symmetry (k := 1) (q := [(1,1),(3,1),(5,5)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,3,5,5,5,5]) (e := ![0,0,4,3,2,0])
  · apply useNat (L := [![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [← fast_eq]; decide +kernel
  · decide +kernel
theorem heavyRow11 : Solved [(1,10),(3,2),(5,5)] := by
  apply symmetry (k := 1) (q := [(1,1),(3,1),(5,5)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,3,5,5,5,5]) (e := ![0,0,4,3,2,0])
  · apply useNat (L := [![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [← fast_eq]; decide +kernel
  · decide +kernel
theorem heavyRow12 : Solved [(1,10),(3,3),(5,4)] := by
  apply symmetry (k := 43) (q := [(1,3),(41,4),(43,10)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,1,41,43,43]) (e := ![2,1,0,3,9,7])
  · apply useNat (L := [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,0,1,-1],![1,1,0,1,-1,0],![1,1,0,1,0,-1],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,1,1,-1,0],![1,0,1,1,0,-1],![1,0,-1,0,1,-1],![1,0,-1,0,-1,1],![1,0,0,1,1,1],![0,1,1,1,-1,0],![0,1,1,1,0,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,1,1],![0,0,1,1,1,1],![1,1,-1,1,1,1],![1,-1,1,1,1,1],![1,-1,-1,-1,-1,-1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC57]; decide
  · decide +kernel
theorem heavyRow13 : Solved [(1,10),(3,4),(5,3)] := by
  apply symmetry (k := 51) (q := [(1,3),(25,4),(51,10)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,1,25,51,51]) (e := ![2,1,0,3,9,1])
  · apply useNat (L := [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,0,1,-1],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,-1,0,1,-1],![1,0,-1,0,-1,1],![1,0,0,1,1,1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,1,1],![0,0,1,1,1,1],![1,1,-1,1,1,1],![1,-1,1,1,1,1],![1,-1,-1,-1,-1,-1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC52]; decide
  · decide +kernel
theorem heavyRow14 : Solved [(1,10),(3,5),(5,2)] := by
  apply symmetry (k := 51) (q := [(1,2),(25,5),(51,10)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,25,25,25,51]) (e := ![1,0,4,3,2,7])
  · apply useNat (L := [![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,1,1,0,-1],![1,0,1,0,1,-1],![1,0,0,1,1,-1],![0,1,1,1,0,-1],![0,1,1,0,1,-1],![0,1,0,1,1,-1],![1,1,1,1,1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC32]; decide
  · decide +kernel
theorem heavyRow15 : Solved [(1,10),(3,6),(5,1)] := by
  apply symmetry (k := 51) (q := [(1,1),(25,6),(51,10)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,25,25,25,25,51]) (e := ![0,5,4,3,2,5])
  · apply useNat (L := [![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,1,1,0,0,-1],![1,1,0,1,0,-1],![1,1,0,0,1,-1],![1,0,1,1,0,-1],![1,0,1,0,1,-1],![1,0,0,1,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![1,1,1,1,-1,-1],![1,1,1,-1,1,-1],![1,1,-1,1,1,-1],![1,-1,1,1,1,-1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC18]; decide
  · decide +kernel
theorem heavyRow16 : Solved [(1,10),(3,7),(5,0)] := by
  apply symmetry (k := 43) (q := [(1,7),(43,10)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,1,1,43,43]) (e := ![5,6,4,2,9,2])
  · apply useNat (L := [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![1,0,0,-1,0,0],![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,0,1,-1,0,0],![0,0,0,0,1,-1],![1,1,-1,-1,0,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,-1,0,1,-1],![1,0,-1,0,-1,1],![1,0,0,-1,1,-1],![1,0,0,-1,-1,1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,1,-1,-1,1,-1],![1,1,-1,-1,-1,1],![1,-1,1,-1,1,-1],![1,-1,1,-1,-1,1],![1,-1,-1,1,1,-1],![1,-1,-1,1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC10]; decide
  · decide +kernel
theorem heavyRow17 : Solved [(1,11),(3,0),(5,6)] := by
  apply symmetry (k := 51) (q := [(1,6),(51,11)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,1,1,51,51]) (e := ![4,5,3,1,10,5])
  · apply useNat (L := [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![1,0,0,-1,0,0],![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,0,1,-1,0,0],![0,0,0,0,1,-1],![1,1,-1,-1,0,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,-1,0,1,-1],![1,0,-1,0,-1,1],![1,0,0,-1,1,-1],![1,0,0,-1,-1,1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,1,-1,-1,1,-1],![1,1,-1,-1,-1,1],![1,-1,1,-1,1,-1],![1,-1,1,-1,-1,1],![1,-1,-1,1,1,-1],![1,-1,-1,1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC9]; decide
  · decide +kernel
theorem heavyRow18 : Solved [(1,11),(3,1),(5,5)] := by
  apply symmetry (k := 1) (q := [(1,1),(3,1),(5,5)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,3,5,5,5,5]) (e := ![0,0,4,3,2,0])
  · apply useNat (L := [![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [← fast_eq]; decide +kernel
  · decide +kernel
theorem heavyRow19 : Solved [(1,11),(3,2),(5,4)] := by
  apply symmetry (k := 43) (q := [(1,2),(41,4),(43,11)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,41,41,43,43]) (e := ![1,0,3,2,10,5])
  · apply useNat (L := [![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,0,0,1,-1],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,1,1,0,-1,0],![1,1,1,0,0,-1],![1,1,0,1,-1,0],![1,1,0,1,0,-1],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,1,0,1,1],![1,0,0,1,1,1],![0,1,1,0,1,1],![0,1,0,1,1,1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,-1,1,-1,1,-1],![1,-1,1,-1,-1,1],![1,-1,-1,1,1,-1],![1,-1,-1,1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC39]; decide
  · decide +kernel
theorem heavyRow20 : Solved [(1,11),(3,3),(5,3)] := by
  apply symmetry (k := 51) (q := [(1,3),(25,3),(51,11)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,1,25,51,51]) (e := ![2,1,0,2,10,1])
  · apply useNat (L := [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,0,1,-1],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,-1,0,1,-1],![1,0,-1,0,-1,1],![1,0,0,1,1,1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,1,1],![0,0,1,1,1,1],![1,1,-1,1,1,1],![1,-1,1,1,1,1],![1,-1,-1,-1,-1,-1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC51]; decide
  · decide +kernel
theorem heavyRow21 : Solved [(1,11),(3,4),(5,2)] := by
  apply symmetry (k := 51) (q := [(1,2),(25,4),(51,11)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,25,25,51,51]) (e := ![1,0,3,2,10,5])
  · apply useNat (L := [![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,0,0,1,-1],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,1,1,-1,0],![1,0,1,1,0,-1],![1,0,1,0,1,1],![1,0,0,1,1,1],![0,1,1,1,-1,0],![0,1,1,1,0,-1],![0,1,1,0,1,1],![0,1,0,1,1,1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,-1,1,-1,1,-1],![1,-1,1,-1,-1,1],![1,-1,-1,1,1,-1],![1,-1,-1,1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC31]; decide
  · decide +kernel
theorem heavyRow22 : Solved [(1,11),(3,5),(5,1)] := by
  apply symmetry (k := 51) (q := [(1,1),(25,5),(51,11)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,25,25,25,25,51]) (e := ![0,4,3,2,1,9])
  · apply useNat (L := [![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,1,1,0,0,-1],![1,1,0,1,0,-1],![1,1,0,0,1,-1],![1,0,1,1,0,-1],![1,0,1,0,1,-1],![1,0,0,1,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![1,1,1,1,-1,-1],![1,1,1,-1,1,-1],![1,1,-1,1,1,-1],![1,-1,1,1,1,-1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC17]; decide
  · decide +kernel
theorem heavyRow23 : Solved [(1,11),(3,6),(5,0)] := by
  apply symmetry (k := 43) (q := [(1,6),(43,11)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,1,1,43,43]) (e := ![4,5,3,1,10,5])
  · apply useNat (L := [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![1,0,0,-1,0,0],![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,0,1,-1,0,0],![0,0,0,0,1,-1],![1,1,-1,-1,0,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,-1,0,1,-1],![1,0,-1,0,-1,1],![1,0,0,-1,1,-1],![1,0,0,-1,-1,1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,1,-1,-1,1,-1],![1,1,-1,-1,-1,1],![1,-1,1,-1,1,-1],![1,-1,1,-1,-1,1],![1,-1,-1,1,1,-1],![1,-1,-1,1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC9]; decide
  · decide +kernel
theorem heavyRow24 : Solved [(1,12),(3,0),(5,5)] := by
  apply symmetry (k := 51) (q := [(1,5),(51,12)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,1,1,51,51]) (e := ![4,3,2,0,11,8])
  · apply useNat (L := [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![1,0,0,-1,0,0],![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,0,1,-1,0,0],![0,0,0,0,1,-1],![1,1,-1,-1,0,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,-1,0,1,-1],![1,0,-1,0,-1,1],![1,0,0,-1,1,-1],![1,0,0,-1,-1,1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,1,-1,-1,1,-1],![1,1,-1,-1,-1,1],![1,-1,1,-1,1,-1],![1,-1,1,-1,-1,1],![1,-1,-1,1,1,-1],![1,-1,-1,1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC8]; decide
  · decide +kernel
theorem heavyRow25 : Solved [(1,12),(3,1),(5,4)] := by
  apply symmetry (k := 43) (q := [(1,1),(41,4),(43,12)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,41,41,41,43,43]) (e := ![0,3,2,1,10,0])
  · apply useNat (L := [![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,0,1,-1,0,0],![0,0,0,0,1,-1],![1,1,0,0,1,1],![1,0,1,0,1,1],![1,0,0,1,1,1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,1,1,-1,1,1],![1,1,-1,1,1,1],![1,-1,1,1,1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC22]; decide
  · decide +kernel
theorem heavyRow26 : Solved [(1,12),(3,2),(5,3)] := by
  apply symmetry (k := 43) (q := [(1,2),(41,3),(43,12)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,41,41,43,43]) (e := ![1,0,2,1,11,6])
  · apply useNat (L := [![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,0,0,1,-1],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,1,1,0,-1,0],![1,1,1,0,0,-1],![1,1,0,1,-1,0],![1,1,0,1,0,-1],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,1,0,1,1],![1,0,0,1,1,1],![0,1,1,0,1,1],![0,1,0,1,1,1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,-1,1,-1,1,-1],![1,-1,1,-1,-1,1],![1,-1,-1,1,1,-1],![1,-1,-1,1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC38]; decide
  · decide +kernel
theorem heavyRow27 : Solved [(1,12),(3,3),(5,2)] := by
  apply symmetry (k := 51) (q := [(1,2),(25,3),(51,12)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,25,25,51,51]) (e := ![1,0,2,1,11,6])
  · apply useNat (L := [![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,0,0,1,-1],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,1,1,-1,0],![1,0,1,1,0,-1],![1,0,1,0,1,1],![1,0,0,1,1,1],![0,1,1,1,-1,0],![0,1,1,1,0,-1],![0,1,1,0,1,1],![0,1,0,1,1,1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,-1,1,-1,1,-1],![1,-1,1,-1,-1,1],![1,-1,-1,1,1,-1],![1,-1,-1,1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC30]; decide
  · decide +kernel
theorem heavyRow28 : Solved [(1,12),(3,4),(5,1)] := by
  apply symmetry (k := 51) (q := [(1,1),(25,4),(51,12)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,25,25,25,51,51]) (e := ![0,2,3,1,11,5])
  · apply useNat (L := [![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,0,1,-1,0,0],![0,0,0,0,1,-1],![1,1,1,0,-1,0],![1,1,1,0,0,-1],![1,1,0,1,-1,0],![1,1,0,1,0,-1],![1,1,0,0,1,1],![1,0,1,1,-1,0],![1,0,1,1,0,-1],![1,0,1,0,1,1],![1,0,0,1,1,1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,1,1,-1,1,1],![1,1,-1,1,1,1],![1,-1,1,1,1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC16]; decide
  · decide +kernel
theorem heavyRow29 : Solved [(1,12),(3,5),(5,0)] := by
  apply symmetry (k := 43) (q := [(1,5),(43,12)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,1,1,43,43]) (e := ![4,3,2,0,11,8])
  · apply useNat (L := [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![1,0,0,-1,0,0],![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,0,1,-1,0,0],![0,0,0,0,1,-1],![1,1,-1,-1,0,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,-1,0,1,-1],![1,0,-1,0,-1,1],![1,0,0,-1,1,-1],![1,0,0,-1,-1,1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,1,-1,-1,1,-1],![1,1,-1,-1,-1,1],![1,-1,1,-1,1,-1],![1,-1,1,-1,-1,1],![1,-1,-1,1,1,-1],![1,-1,-1,1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC8]; decide
  · decide +kernel
theorem heavyRow30 : Solved [(1,13),(3,0),(5,4)] := by
  apply symmetry (k := 51) (q := [(1,4),(51,13)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,1,51,51,51]) (e := ![2,3,0,12,6,1])
  · apply useNat (L := [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,-1,0,1,0,-1],![1,-1,0,-1,0,1],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![1,0,-1,1,0,-1],![1,0,-1,-1,0,1],![1,0,-1,0,1,-1],![1,0,-1,0,-1,1],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC7]; decide
  · decide +kernel
theorem heavyRow31 : Solved [(1,13),(3,1),(5,3)] := by
  apply symmetry (k := 43) (q := [(1,1),(41,3),(43,13)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,41,41,41,43,43]) (e := ![0,2,1,0,12,1])
  · apply useNat (L := [![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,0,1,-1,0,0],![0,0,0,0,1,-1],![1,1,0,0,1,1],![1,0,1,0,1,1],![1,0,0,1,1,1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,1,1,-1,1,1],![1,1,-1,1,1,1],![1,-1,1,1,1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC21]; decide
  · decide +kernel
theorem heavyRow32 : Solved [(1,13),(3,2),(5,2)] := by
  apply symmetry (k := 51) (q := [(1,2),(25,2),(51,13)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,25,51,51,51]) (e := ![1,0,1,12,5,0])
  · apply useNat (L := [![1,-1,0,0,0,0],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,-1,0,1,0,-1],![1,-1,0,-1,0,1],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,1,1,1,0],![1,0,1,1,0,1],![1,0,1,0,1,1],![0,1,1,1,1,0],![0,1,1,1,0,1],![0,1,1,0,1,1],![0,0,1,-1,-1,-1],![1,-1,1,-1,-1,-1],![1,-1,-1,1,1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC29]; decide
  · decide +kernel
theorem heavyRow33 : Solved [(1,13),(3,3),(5,1)] := by
  apply symmetry (k := 51) (q := [(1,1),(25,3),(51,13)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,25,25,25,51,51]) (e := ![0,2,1,0,12,7])
  · apply useNat (L := [![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,0,1,-1,0,0],![0,0,0,0,1,-1],![1,1,1,0,-1,0],![1,1,1,0,0,-1],![1,1,0,1,-1,0],![1,1,0,1,0,-1],![1,1,0,0,1,1],![1,0,1,1,-1,0],![1,0,1,1,0,-1],![1,0,1,0,1,1],![1,0,0,1,1,1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,1,1,-1,1,1],![1,1,-1,1,1,1],![1,-1,1,1,1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC15]; decide
  · decide +kernel
theorem heavyRow34 : Solved [(1,13),(3,4),(5,0)] := by
  apply symmetry (k := 43) (q := [(1,4),(43,13)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,1,43,43,43]) (e := ![2,3,1,12,11,1])
  · apply useNat (L := [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,-1,0,1,0,-1],![1,-1,0,-1,0,1],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![1,0,-1,1,0,-1],![1,0,-1,-1,0,1],![1,0,-1,0,1,-1],![1,0,-1,0,-1,1],![1,0,0,-1,-1,-1],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,-1,-1,-1],![0,0,1,-1,-1,-1],![1,1,-1,-1,-1,-1],![1,-1,1,-1,-1,-1],![1,-1,-1,1,1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC6]; decide
  · decide +kernel
theorem heavyRow35 : Solved [(1,14),(3,0),(5,3)] := by
  apply symmetry (k := 51) (q := [(1,3),(51,14)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,1,51,51,51]) (e := ![2,1,0,13,7,1])
  · apply useNat (L := [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,-1,0,1,0,-1],![1,-1,0,-1,0,1],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![1,0,-1,1,0,-1],![1,0,-1,-1,0,1],![1,0,-1,0,1,-1],![1,0,-1,0,-1,1],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC5]; decide
  · decide +kernel
theorem heavyRow36 : Solved [(1,14),(3,1),(5,2)] := by
  apply symmetry (k := 43) (q := [(1,1),(41,2),(43,14)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,41,41,43,43,43]) (e := ![0,1,0,13,5,0])
  · apply useNat (L := [![0,1,-1,0,0,0],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![1,1,0,1,1,0],![1,1,0,1,0,1],![1,1,0,0,1,1],![1,0,1,1,1,0],![1,0,1,1,0,1],![1,0,1,0,1,1],![1,0,0,-1,-1,-1],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![1,1,-1,-1,-1,-1],![1,-1,1,-1,-1,-1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC20]; decide
  · decide +kernel
theorem heavyRow37 : Solved [(1,14),(3,2),(5,1)] := by
  apply symmetry (k := 51) (q := [(1,1),(25,2),(51,14)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,25,25,51,51,51]) (e := ![0,1,0,13,8,2])
  · apply useNat (L := [![0,1,-1,0,0,0],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![1,1,1,-1,0,0],![1,1,1,0,-1,0],![1,1,1,0,0,-1],![1,1,0,1,1,0],![1,1,0,1,0,1],![1,1,0,0,1,1],![1,0,1,1,1,0],![1,0,1,1,0,1],![1,0,1,0,1,1],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,-1,-1,-1],![0,0,1,-1,-1,-1],![1,1,1,1,-1,-1],![1,1,1,-1,1,-1],![1,1,1,-1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC14]; decide
  · decide +kernel
theorem heavyRow38 : Solved [(1,14),(3,3),(5,0)] := by
  apply symmetry (k := 43) (q := [(1,3),(43,14)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,1,43,43,43]) (e := ![2,1,0,13,12,2])
  · apply useNat (L := [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,-1,0,1,0,-1],![1,-1,0,-1,0,1],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![1,0,-1,1,0,-1],![1,0,-1,-1,0,1],![1,0,-1,0,1,-1],![1,0,-1,0,-1,1],![1,0,0,-1,-1,-1],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,-1,-1,-1],![0,0,1,-1,-1,-1],![1,1,-1,-1,-1,-1],![1,-1,1,-1,-1,-1],![1,-1,-1,1,1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC4]; decide
  · decide +kernel
theorem heavyRow39 : Solved [(1,15),(3,0),(5,2)] := by
  apply symmetry (k := 51) (q := [(1,2),(51,15)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,51,51,51,51]) (e := ![1,0,14,10,3,0])
  · apply useNat (L := [![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,1,0,0,-1],![1,-1,-1,0,0,1],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,-1,0,1,0,-1],![1,-1,0,-1,0,1],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,-1,1,1,-1,-1],![1,-1,1,-1,1,-1],![1,-1,1,-1,-1,1],![1,-1,-1,1,1,-1],![1,-1,-1,1,-1,1],![1,-1,-1,-1,1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC3]; decide
  · decide +kernel
theorem heavyRow40 : Solved [(1,15),(3,1),(5,1)] := by
  apply symmetry (k := 51) (q := [(1,1),(25,1),(51,15)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,25,51,51,51,51]) (e := ![0,0,14,6,2,1])
  · apply useNat (L := [![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![1,1,1,1,0,0],![1,1,1,0,1,0],![1,1,1,0,0,1],![1,1,0,1,1,0],![1,1,0,1,0,1],![1,1,0,0,1,1],![0,1,-1,-1,-1,0],![0,1,-1,-1,0,-1],![0,1,-1,0,-1,-1],![0,1,0,-1,-1,-1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,1,1,1,1,-1],![1,1,1,1,-1,1],![1,1,1,-1,1,1],![1,1,-1,1,1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC13]; decide
  · decide +kernel
theorem heavyRow41 : Solved [(1,15),(3,2),(5,0)] := by
  apply symmetry (k := 43) (q := [(1,2),(43,15)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,1,43,43,43,43]) (e := ![1,0,14,13,7,1])
  · apply useNat (L := [![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,1,0,0,-1],![1,-1,-1,0,0,1],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,-1,0,1,0,-1],![1,-1,0,-1,0,1],![1,-1,0,0,1,-1],![1,-1,0,0,-1,1],![1,0,-1,-1,-1,0],![1,0,-1,-1,0,-1],![1,0,-1,0,-1,-1],![1,0,0,-1,-1,-1],![0,1,-1,-1,-1,0],![0,1,-1,-1,0,-1],![0,1,-1,0,-1,-1],![0,1,0,-1,-1,-1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,-1,1,1,-1,-1],![1,-1,1,-1,1,-1],![1,-1,1,-1,-1,1],![1,-1,-1,1,1,-1],![1,-1,-1,1,-1,1],![1,-1,-1,-1,1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC2]; decide
  · decide +kernel
theorem heavyRow42 : Solved [(1,16),(3,0),(5,1)] := by
  apply symmetry (k := 51) (q := [(1,1),(51,16)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,51,51,51,51,51]) (e := ![0,15,8,2,1,0])
  · apply useNat (L := [![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,1,1,1,1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC1]; decide
  · decide +kernel
theorem heavyRow43 : Solved [(1,16),(3,1),(5,0)] := by
  apply symmetry (k := 43) (q := [(1,1),(43,16)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (r := asInt ![1,43,43,43,43,43]) (e := ![0,15,13,11,1,0])
  · apply useNat (L := [![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![1,-1,-1,-1,0,0],![1,-1,-1,0,-1,0],![1,-1,-1,0,0,-1],![1,-1,0,-1,-1,0],![1,-1,0,-1,0,-1],![1,-1,0,0,-1,-1],![1,0,-1,-1,-1,0],![1,0,-1,-1,0,-1],![1,0,-1,0,-1,-1],![1,0,0,-1,-1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1],![1,1,-1,-1,-1,-1],![1,-1,1,-1,-1,-1],![1,-1,-1,1,-1,-1],![1,-1,-1,-1,1,-1],![1,-1,-1,-1,-1,1]])
    · apply natSound; decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [lowC0]; decide
  · decide +kernel
def heavyTable : List Profile := [[(1,9),(3,0),(5,8)],
[(1,9),(3,1),(5,7)],
[(1,9),(3,2),(5,6)],
[(1,9),(3,3),(5,5)],
[(1,9),(3,4),(5,4)],
[(1,9),(3,5),(5,3)],
[(1,9),(3,6),(5,2)],
[(1,9),(3,7),(5,1)],
[(1,9),(3,8),(5,0)],
[(1,10),(3,0),(5,7)],
[(1,10),(3,1),(5,6)],
[(1,10),(3,2),(5,5)],
[(1,10),(3,3),(5,4)],
[(1,10),(3,4),(5,3)],
[(1,10),(3,5),(5,2)],
[(1,10),(3,6),(5,1)],
[(1,10),(3,7),(5,0)],
[(1,11),(3,0),(5,6)],
[(1,11),(3,1),(5,5)],
[(1,11),(3,2),(5,4)],
[(1,11),(3,3),(5,3)],
[(1,11),(3,4),(5,2)],
[(1,11),(3,5),(5,1)],
[(1,11),(3,6),(5,0)],
[(1,12),(3,0),(5,5)],
[(1,12),(3,1),(5,4)],
[(1,12),(3,2),(5,3)],
[(1,12),(3,3),(5,2)],
[(1,12),(3,4),(5,1)],
[(1,12),(3,5),(5,0)],
[(1,13),(3,0),(5,4)],
[(1,13),(3,1),(5,3)],
[(1,13),(3,2),(5,2)],
[(1,13),(3,3),(5,1)],
[(1,13),(3,4),(5,0)],
[(1,14),(3,0),(5,3)],
[(1,14),(3,1),(5,2)],
[(1,14),(3,2),(5,1)],
[(1,14),(3,3),(5,0)],
[(1,15),(3,0),(5,2)],
[(1,15),(3,1),(5,1)],
[(1,15),(3,2),(5,0)],
[(1,16),(3,0),(5,1)],
[(1,16),(3,1),(5,0)]]
theorem heavySolved : AllSolved heavyTable := by
  unfold heavyTable
  apply addSolved heavyRow0
  apply addSolved heavyRow1
  apply addSolved heavyRow2
  apply addSolved heavyRow3
  apply addSolved heavyRow4
  apply addSolved heavyRow5
  apply addSolved heavyRow6
  apply addSolved heavyRow7
  apply addSolved heavyRow8
  apply addSolved heavyRow9
  apply addSolved heavyRow10
  apply addSolved heavyRow11
  apply addSolved heavyRow12
  apply addSolved heavyRow13
  apply addSolved heavyRow14
  apply addSolved heavyRow15
  apply addSolved heavyRow16
  apply addSolved heavyRow17
  apply addSolved heavyRow18
  apply addSolved heavyRow19
  apply addSolved heavyRow20
  apply addSolved heavyRow21
  apply addSolved heavyRow22
  apply addSolved heavyRow23
  apply addSolved heavyRow24
  apply addSolved heavyRow25
  apply addSolved heavyRow26
  apply addSolved heavyRow27
  apply addSolved heavyRow28
  apply addSolved heavyRow29
  apply addSolved heavyRow30
  apply addSolved heavyRow31
  apply addSolved heavyRow32
  apply addSolved heavyRow33
  apply addSolved heavyRow34
  apply addSolved heavyRow35
  apply addSolved heavyRow36
  apply addSolved heavyRow37
  apply addSolved heavyRow38
  apply addSolved heavyRow39
  apply addSolved heavyRow40
  apply addSolved heavyRow41
  apply addSolved heavyRow42
  apply addSolved heavyRow43
  exact nilSolved
theorem heavyComplete : ∀ (a : Fin 8) (b : Fin 9), b.val ≤ 8 - a.val →
    [(1,9+a.val),(3,b.val),(5,8-a.val-b.val)] ∈ heavyTable := by decide +kernel
#print axioms heavySolved
end H17Proof

