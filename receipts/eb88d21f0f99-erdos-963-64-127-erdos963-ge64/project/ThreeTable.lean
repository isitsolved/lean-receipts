import Symmetry
import TripleCheck
import LowCoeff
namespace H17Proof
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem threeCover0 : Covers ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![1,0,0,1,1,-1],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,0,1,1,-1],![0,0,1,1,1,-1],![1,1,-1,1,1,-1],![1,-1,1,1,1,-1],![1,-1,-1,-1,-1,1]] : List Vec).toFinset (asInt ![1,1,1,25,25,51]) := natSound (by decide +kernel)
theorem threeND0 : ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![1,0,0,1,1,-1],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,0,1,1,-1],![0,0,1,1,1,-1],![1,1,-1,1,1,-1],![1,-1,1,1,1,-1],![1,-1,-1,-1,-1,1]] : List Vec).Nodup := by decide +kernel
theorem threeCover1 : Covers ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,1,1,0,-1],![1,0,1,0,1,-1],![1,0,0,1,1,-1],![0,1,1,1,0,-1],![0,1,1,0,1,-1],![0,1,0,1,1,-1],![1,1,1,1,1,1]] : List Vec).toFinset (asInt ![1,1,25,25,25,51]) := natSound (by decide +kernel)
theorem threeND1 : ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,1,1,0,-1],![1,0,1,0,1,-1],![1,0,0,1,1,-1],![0,1,1,1,0,-1],![0,1,1,0,1,-1],![0,1,0,1,1,-1],![1,1,1,1,1,1]] : List Vec).Nodup := by decide +kernel
theorem threeCover2 : Covers ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]] : List Vec).toFinset (asInt ![1,25,25,25,25,25]) := natSound (by decide +kernel)
theorem threeND2 : ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]] : List Vec).Nodup := by decide +kernel
theorem threeCover3 : Covers ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![1,0,0,-1,-1,-1],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,0,-1,-1,-1],![0,0,1,-1,-1,-1],![1,1,-1,-1,-1,-1],![1,-1,1,-1,-1,-1],![1,-1,-1,1,1,1]] : List Vec).toFinset (asInt ![1,1,1,37,37,55]) := natSound (by decide +kernel)
theorem threeND3 : ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![1,0,0,-1,-1,-1],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,0,-1,-1,-1],![0,0,1,-1,-1,-1],![1,1,-1,-1,-1,-1],![1,-1,1,-1,-1,-1],![1,-1,-1,1,1,1]] : List Vec).Nodup := by decide +kernel
theorem threeCover4 : Covers ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,-1,0,-1],![1,0,-1,0,-1,-1],![1,0,0,-1,-1,-1],![0,1,-1,-1,0,-1],![0,1,-1,0,-1,-1],![0,1,0,-1,-1,-1]] : List Vec).toFinset (asInt ![1,1,37,37,37,55]) := natSound (by decide +kernel)
theorem threeND4 : ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,-1,0,-1],![1,0,-1,0,-1,-1],![1,0,0,-1,-1,-1],![0,1,-1,-1,0,-1],![0,1,-1,0,-1,-1],![0,1,0,-1,-1,-1]] : List Vec).Nodup := by decide +kernel
theorem threeCover5 : Covers ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]] : List Vec).toFinset (asInt ![1,37,37,37,37,37]) := natSound (by decide +kernel)
theorem threeND5 : ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]] : List Vec).Nodup := by decide +kernel
theorem threeCover6 : Covers ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0]] : List Vec).toFinset (asInt ![1,1,1,43,43,57]) := natSound (by decide +kernel)
theorem threeND6 : ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0]] : List Vec).Nodup := by decide +kernel
theorem threeCover7 : Covers ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,-1,-1,0],![0,1,-1,-1,-1,0]] : List Vec).toFinset (asInt ![1,1,43,43,43,57]) := natSound (by decide +kernel)
theorem threeND7 : ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,-1,-1,0],![0,1,-1,-1,-1,0]] : List Vec).Nodup := by decide +kernel
theorem threeCover8 : Covers ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,-1,-1,0,0],![1,-1,-1,0,-1,0],![1,-1,0,-1,-1,0],![1,0,-1,-1,-1,0],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0]] : List Vec).toFinset (asInt ![1,43,43,43,43,57]) := natSound (by decide +kernel)
theorem threeND8 : ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,-1,-1,0,0],![1,-1,-1,0,-1,0],![1,-1,0,-1,-1,0],![1,0,-1,-1,-1,0],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0]] : List Vec).Nodup := by decide +kernel
theorem threeCover9 : Covers ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0]] : List Vec).toFinset (asInt ![1,1,1,23,23,35]) := natSound (by decide +kernel)
theorem threeND9 : ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0]] : List Vec).Nodup := by decide +kernel
theorem threeCover10 : Covers ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0]] : List Vec).toFinset (asInt ![1,1,23,23,23,35]) := natSound (by decide +kernel)
theorem threeND10 : ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0]] : List Vec).Nodup := by decide +kernel
theorem threeCover11 : Covers ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]] : List Vec).toFinset (asInt ![1,23,23,23,23,23]) := natSound (by decide +kernel)
theorem threeND11 : ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]] : List Vec).Nodup := by decide +kernel
theorem threeCover12 : Covers ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0]] : List Vec).toFinset (asInt ![1,1,1,49,49,59]) := natSound (by decide +kernel)
theorem threeND12 : ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0]] : List Vec).Nodup := by decide +kernel
theorem threeCover13 : Covers ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0]] : List Vec).toFinset (asInt ![1,1,49,49,49,59]) := natSound (by decide +kernel)
theorem threeND13 : ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0]] : List Vec).Nodup := by decide +kernel
theorem threeCover14 : Covers ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]] : List Vec).toFinset (asInt ![1,49,49,49,49,49]) := natSound (by decide +kernel)
theorem threeND14 : ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]] : List Vec).Nodup := by decide +kernel
theorem threeCover15 : Covers ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![1,0,0,-1,-1,1],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,0,-1,-1,1],![0,0,1,-1,-1,1],![1,1,-1,-1,-1,1],![1,-1,1,-1,-1,1],![1,-1,-1,1,1,-1]] : List Vec).toFinset (asInt ![1,1,1,29,29,57]) := natSound (by decide +kernel)
theorem threeND15 : ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![1,0,0,-1,-1,1],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,0,-1,-1,1],![0,0,1,-1,-1,1],![1,1,-1,-1,-1,1],![1,-1,1,-1,-1,1],![1,-1,-1,1,1,-1]] : List Vec).Nodup := by decide +kernel
theorem threeCover16 : Covers ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,-1,0,1],![1,0,-1,0,-1,1],![1,0,0,-1,-1,1],![0,1,-1,-1,0,1],![0,1,-1,0,-1,1],![0,1,0,-1,-1,1]] : List Vec).toFinset (asInt ![1,1,29,29,29,57]) := natSound (by decide +kernel)
theorem threeND16 : ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,-1,0,1],![1,0,-1,0,-1,1],![1,0,0,-1,-1,1],![0,1,-1,-1,0,1],![0,1,-1,0,-1,1],![0,1,0,-1,-1,1]] : List Vec).Nodup := by decide +kernel
theorem threeCover17 : Covers ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]] : List Vec).toFinset (asInt ![1,29,29,29,29,29]) := natSound (by decide +kernel)
theorem threeND17 : ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]] : List Vec).Nodup := by decide +kernel
theorem threeCover18 : Covers ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![1,0,0,-1,-1,1],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,0,-1,-1,1],![0,0,1,-1,-1,1],![1,1,-1,-1,-1,1],![1,-1,1,-1,-1,1],![1,-1,-1,1,1,-1]] : List Vec).toFinset (asInt ![1,1,1,19,19,37]) := natSound (by decide +kernel)
theorem threeND18 : ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![1,0,0,-1,-1,1],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,0,-1,-1,1],![0,0,1,-1,-1,1],![1,1,-1,-1,-1,1],![1,-1,1,-1,-1,1],![1,-1,-1,1,1,-1]] : List Vec).Nodup := by decide +kernel
theorem threeCover19 : Covers ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,-1,0,1],![1,0,-1,0,-1,1],![1,0,0,-1,-1,1],![0,1,-1,-1,0,1],![0,1,-1,0,-1,1],![0,1,0,-1,-1,1]] : List Vec).toFinset (asInt ![1,1,19,19,19,37]) := natSound (by decide +kernel)
theorem threeND19 : ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,-1,0,1],![1,0,-1,0,-1,1],![1,0,0,-1,-1,1],![0,1,-1,-1,0,1],![0,1,-1,0,-1,1],![0,1,0,-1,-1,1]] : List Vec).Nodup := by decide +kernel
theorem threeCover20 : Covers ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]] : List Vec).toFinset (asInt ![1,19,19,19,19,19]) := natSound (by decide +kernel)
theorem threeND20 : ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]] : List Vec).Nodup := by decide +kernel
theorem threeCover21 : Covers ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0]] : List Vec).toFinset (asInt ![1,1,1,45,45,53]) := natSound (by decide +kernel)
theorem threeND21 : ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0]] : List Vec).Nodup := by decide +kernel
theorem threeCover22 : Covers ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0]] : List Vec).toFinset (asInt ![1,1,45,45,45,53]) := natSound (by decide +kernel)
theorem threeND22 : ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0]] : List Vec).Nodup := by decide +kernel
theorem threeCover23 : Covers ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]] : List Vec).toFinset (asInt ![1,45,45,45,45,45]) := natSound (by decide +kernel)
theorem threeND23 : ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]] : List Vec).Nodup := by decide +kernel
theorem threeCover24 : Covers ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0]] : List Vec).toFinset (asInt ![1,1,1,43,43,53]) := natSound (by decide +kernel)
theorem threeND24 : ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0]] : List Vec).Nodup := by decide +kernel
theorem threeCover25 : Covers ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,-1,-1,0],![0,1,-1,-1,-1,0]] : List Vec).toFinset (asInt ![1,1,43,43,43,53]) := natSound (by decide +kernel)
theorem threeND25 : ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,-1,-1,0],![0,1,-1,-1,-1,0]] : List Vec).Nodup := by decide +kernel
theorem threeCover26 : Covers ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,-1,-1,0,0],![1,-1,-1,0,-1,0],![1,-1,0,-1,-1,0],![1,0,-1,-1,-1,0],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0]] : List Vec).toFinset (asInt ![1,43,43,43,43,53]) := natSound (by decide +kernel)
theorem threeND26 : ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,-1,-1,0,0],![1,-1,-1,0,-1,0],![1,-1,0,-1,-1,0],![1,0,-1,-1,-1,0],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0]] : List Vec).Nodup := by decide +kernel
theorem threeCover27 : Covers ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0]] : List Vec).toFinset (asInt ![1,1,1,11,11,43]) := natSound (by decide +kernel)
theorem threeND27 : ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0]] : List Vec).Nodup := by decide +kernel
theorem threeCover28 : Covers ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0]] : List Vec).toFinset (asInt ![1,1,11,11,11,43]) := natSound (by decide +kernel)
theorem threeND28 : ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0]] : List Vec).Nodup := by decide +kernel
theorem threeCover29 : Covers ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]] : List Vec).toFinset (asInt ![1,11,11,11,11,11]) := natSound (by decide +kernel)
theorem threeND29 : ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]] : List Vec).Nodup := by decide +kernel
theorem threeCover30 : Covers ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![1,0,0,1,1,-1],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,0,1,1,-1],![0,0,1,1,1,-1],![1,1,-1,1,1,-1],![1,-1,1,1,1,-1],![1,-1,-1,-1,-1,1]] : List Vec).toFinset (asInt ![1,1,1,21,21,43]) := natSound (by decide +kernel)
theorem threeND30 : ([![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![0,0,0,1,-1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,-1,1,-1,0],![1,0,-1,-1,1,0],![1,0,0,1,1,-1],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,0,1,1,-1],![0,0,1,1,1,-1],![1,1,-1,1,1,-1],![1,-1,1,1,1,-1],![1,-1,-1,-1,-1,1]] : List Vec).Nodup := by decide +kernel
theorem threeCover31 : Covers ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,1,1,0,-1],![1,0,1,0,1,-1],![1,0,0,1,1,-1],![0,1,1,1,0,-1],![0,1,1,0,1,-1],![0,1,0,1,1,-1]] : List Vec).toFinset (asInt ![1,1,21,21,21,43]) := natSound (by decide +kernel)
theorem threeND31 : ([![1,-1,0,0,0,0],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,0,1,-1,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0],![1,-1,1,0,-1,0],![1,-1,-1,0,1,0],![1,-1,0,1,-1,0],![1,-1,0,-1,1,0],![1,0,1,1,0,-1],![1,0,1,0,1,-1],![1,0,0,1,1,-1],![0,1,1,1,0,-1],![0,1,1,0,1,-1],![0,1,0,1,1,-1]] : List Vec).Nodup := by decide +kernel
theorem threeCover32 : Covers ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]] : List Vec).toFinset (asInt ![1,21,21,21,21,21]) := natSound (by decide +kernel)
theorem threeND32 : ([![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,1,0,0,-1,0],![0,1,0,0,0,-1],![0,0,1,-1,0,0],![0,0,1,0,-1,0],![0,0,1,0,0,-1],![0,0,0,1,-1,0],![0,0,0,1,0,-1],![0,0,0,0,1,-1],![0,1,1,-1,-1,0],![0,1,-1,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,-1,0,-1],![0,1,-1,1,0,-1],![0,1,-1,-1,0,1],![0,1,1,0,-1,-1],![0,1,-1,0,1,-1],![0,1,-1,0,-1,1],![0,1,0,1,-1,-1],![0,1,0,-1,1,-1],![0,1,0,-1,-1,1],![0,0,1,1,-1,-1],![0,0,1,-1,1,-1],![0,0,1,-1,-1,1]] : List Vec).Nodup := by decide +kernel
theorem threeRow0 : Solved [(1,7),(3,6),(5,4)] := by
  apply symmetry (k := 51) (q := [(1,4),(25,6),(51,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover0 threeND0 ![2,3,1,5,4,1] (by decide +kernel)
    (by rw [lowC65]; decide))
  decide +kernel
theorem threeRow1 : Solved [(1,7),(3,7),(5,3)] := by
  apply symmetry (k := 51) (q := [(1,3),(25,7),(51,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover0 threeND0 ![2,1,0,6,5,2] (by decide +kernel)
    (by rw [lowC49]; decide))
  decide +kernel
theorem threeRow2 : Solved [(1,8),(3,5),(5,4)] := by
  apply symmetry (k := 51) (q := [(1,4),(25,5),(51,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover0 threeND0 ![2,3,1,4,3,3] (by decide +kernel)
    (by rw [lowC64]; decide))
  decide +kernel
theorem threeRow3 : Solved [(1,8),(3,6),(5,3)] := by
  apply symmetry (k := 51) (q := [(1,3),(25,6),(51,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover0 threeND0 ![2,1,0,5,4,4] (by decide +kernel)
    (by rw [lowC48]; decide))
  decide +kernel
theorem threeRow4 : Solved [(1,8),(3,7),(5,2)] := by
  apply symmetry (k := 51) (q := [(1,2),(25,7),(51,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover1 threeND1 ![1,0,6,5,4,1] (by decide +kernel)
    (by rw [lowC34]; decide))
  decide +kernel
theorem threeRow5 : Solved [(1,8),(3,8),(5,1)] := by
  apply symmetry (k := 51) (q := [(1,1),(25,8),(51,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover2 threeND2 ![0,7,6,5,4,3] (by decide +kernel)
    (by rw [lowC12]; decide))
  decide +kernel
theorem threeRow6 : Solved [(1,7),(3,6),(7,4)] := by
  apply symmetry (k := 55) (q := [(1,4),(37,6),(55,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover3 threeND3 ![2,3,1,5,4,1] (by decide +kernel)
    (by rw [lowC70]; decide))
  decide +kernel
theorem threeRow7 : Solved [(1,7),(3,7),(7,3)] := by
  apply symmetry (k := 55) (q := [(1,3),(37,7),(55,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover3 threeND3 ![2,1,0,6,5,2] (by decide +kernel)
    (by rw [lowC55]; decide))
  decide +kernel
theorem threeRow8 : Solved [(1,8),(3,5),(7,4)] := by
  apply symmetry (k := 55) (q := [(1,4),(37,5),(55,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover3 threeND3 ![2,3,1,4,3,3] (by decide +kernel)
    (by rw [lowC69]; decide))
  decide +kernel
theorem threeRow9 : Solved [(1,8),(3,6),(7,3)] := by
  apply symmetry (k := 55) (q := [(1,3),(37,6),(55,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover3 threeND3 ![2,1,0,5,4,4] (by decide +kernel)
    (by rw [lowC54]; decide))
  decide +kernel
theorem threeRow10 : Solved [(1,8),(3,7),(7,2)] := by
  apply symmetry (k := 55) (q := [(1,2),(37,7),(55,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover4 threeND4 ![1,0,6,5,3,1] (by decide +kernel)
    (by rw [lowC36]; decide))
  decide +kernel
theorem threeRow11 : Solved [(1,8),(3,8),(7,1)] := by
  apply symmetry (k := 55) (q := [(1,1),(37,8),(55,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover5 threeND5 ![0,7,6,5,4,3] (by decide +kernel)
    (by rw [lowC12]; decide))
  decide +kernel
theorem threeRow12 : Solved [(1,7),(3,6),(9,4)] := by
  apply symmetry (k := 57) (q := [(1,4),(43,6),(57,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover6 threeND6 ![2,3,0,5,0,0] (by decide +kernel)
    (by rw [lowC59]; decide))
  decide +kernel
theorem threeRow13 : Solved [(1,7),(3,7),(9,3)] := by
  apply symmetry (k := 57) (q := [(1,3),(43,7),(57,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover6 threeND6 ![2,1,0,6,1,0] (by decide +kernel)
    (by rw [lowC43]; decide))
  decide +kernel
theorem threeRow14 : Solved [(1,8),(3,5),(9,4)] := by
  apply symmetry (k := 57) (q := [(1,4),(43,5),(57,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover6 threeND6 ![2,3,0,4,1,0] (by decide +kernel)
    (by rw [lowC58]; decide))
  decide +kernel
theorem threeRow15 : Solved [(1,8),(3,6),(9,3)] := by
  apply symmetry (k := 57) (q := [(1,3),(43,6),(57,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover6 threeND6 ![2,1,0,5,2,0] (by decide +kernel)
    (by rw [lowC42]; decide))
  decide +kernel
theorem threeRow16 : Solved [(1,8),(3,7),(9,2)] := by
  apply symmetry (k := 57) (q := [(1,2),(43,7),(57,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover7 threeND7 ![1,0,6,4,1,0] (by decide +kernel)
    (by rw [lowC40]; decide))
  decide +kernel
theorem threeRow17 : Solved [(1,8),(3,8),(9,1)] := by
  apply symmetry (k := 57) (q := [(1,1),(43,8),(57,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover8 threeND8 ![0,7,5,1,0,0] (by decide +kernel)
    (by rw [lowC23]; decide))
  decide +kernel
theorem threeRow18 : Solved [(1,7),(3,6),(11,4)] := by
  apply symmetry (k := 35) (q := [(1,4),(23,6),(35,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover9 threeND9 ![2,3,0,5,0,0] (by decide +kernel)
    (by rw [lowC59]; decide))
  decide +kernel
theorem threeRow19 : Solved [(1,7),(3,7),(11,3)] := by
  apply symmetry (k := 35) (q := [(1,3),(23,7),(35,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover9 threeND9 ![2,1,0,6,1,0] (by decide +kernel)
    (by rw [lowC43]; decide))
  decide +kernel
theorem threeRow20 : Solved [(1,8),(3,5),(11,4)] := by
  apply symmetry (k := 35) (q := [(1,4),(23,5),(35,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover9 threeND9 ![2,3,0,4,1,0] (by decide +kernel)
    (by rw [lowC58]; decide))
  decide +kernel
theorem threeRow21 : Solved [(1,8),(3,6),(11,3)] := by
  apply symmetry (k := 35) (q := [(1,3),(23,6),(35,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover9 threeND9 ![2,1,0,5,2,0] (by decide +kernel)
    (by rw [lowC42]; decide))
  decide +kernel
theorem threeRow22 : Solved [(1,8),(3,7),(11,2)] := by
  apply symmetry (k := 35) (q := [(1,2),(23,7),(35,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover10 threeND10 ![1,0,6,3,0,0] (by decide +kernel)
    (by rw [lowC24]; decide))
  decide +kernel
theorem threeRow23 : Solved [(1,8),(3,8),(11,1)] := by
  apply symmetry (k := 35) (q := [(1,1),(23,8),(35,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover11 threeND11 ![0,7,6,5,4,3] (by decide +kernel)
    (by rw [lowC12]; decide))
  decide +kernel
theorem threeRow24 : Solved [(1,7),(3,6),(13,4)] := by
  apply symmetry (k := 59) (q := [(1,4),(49,6),(59,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover12 threeND12 ![2,3,0,5,0,0] (by decide +kernel)
    (by rw [lowC59]; decide))
  decide +kernel
theorem threeRow25 : Solved [(1,7),(3,7),(13,3)] := by
  apply symmetry (k := 59) (q := [(1,3),(49,7),(59,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover12 threeND12 ![2,1,0,6,1,0] (by decide +kernel)
    (by rw [lowC43]; decide))
  decide +kernel
theorem threeRow26 : Solved [(1,8),(3,5),(13,4)] := by
  apply symmetry (k := 59) (q := [(1,4),(49,5),(59,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover12 threeND12 ![2,3,0,4,1,0] (by decide +kernel)
    (by rw [lowC58]; decide))
  decide +kernel
theorem threeRow27 : Solved [(1,8),(3,6),(13,3)] := by
  apply symmetry (k := 59) (q := [(1,3),(49,6),(59,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover12 threeND12 ![2,1,0,5,2,0] (by decide +kernel)
    (by rw [lowC42]; decide))
  decide +kernel
theorem threeRow28 : Solved [(1,8),(3,7),(13,2)] := by
  apply symmetry (k := 59) (q := [(1,2),(49,7),(59,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover13 threeND13 ![1,0,6,3,0,0] (by decide +kernel)
    (by rw [lowC24]; decide))
  decide +kernel
theorem threeRow29 : Solved [(1,8),(3,8),(13,1)] := by
  apply symmetry (k := 59) (q := [(1,1),(49,8),(59,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover14 threeND14 ![0,7,6,5,4,3] (by decide +kernel)
    (by rw [lowC12]; decide))
  decide +kernel
theorem threeRow30 : Solved [(1,7),(5,6),(9,4)] := by
  apply symmetry (k := 57) (q := [(1,4),(29,6),(57,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover15 threeND15 ![2,3,1,5,4,1] (by decide +kernel)
    (by rw [lowC61]; decide))
  decide +kernel
theorem threeRow31 : Solved [(1,7),(5,7),(9,3)] := by
  apply symmetry (k := 57) (q := [(1,3),(29,7),(57,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover15 threeND15 ![2,1,0,6,5,2] (by decide +kernel)
    (by rw [lowC46]; decide))
  decide +kernel
theorem threeRow32 : Solved [(1,8),(5,5),(9,4)] := by
  apply symmetry (k := 57) (q := [(1,4),(29,5),(57,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover15 threeND15 ![2,3,1,4,3,3] (by decide +kernel)
    (by rw [lowC60]; decide))
  decide +kernel
theorem threeRow33 : Solved [(1,8),(5,6),(9,3)] := by
  apply symmetry (k := 57) (q := [(1,3),(29,6),(57,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover15 threeND15 ![2,1,0,5,4,4] (by decide +kernel)
    (by rw [lowC45]; decide))
  decide +kernel
theorem threeRow34 : Solved [(1,8),(5,7),(9,2)] := by
  apply symmetry (k := 57) (q := [(1,2),(29,7),(57,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover16 threeND16 ![1,0,6,5,3,1] (by decide +kernel)
    (by rw [lowC25]; decide))
  decide +kernel
theorem threeRow35 : Solved [(1,8),(5,8),(9,1)] := by
  apply symmetry (k := 57) (q := [(1,1),(29,8),(57,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover17 threeND17 ![0,7,6,5,4,3] (by decide +kernel)
    (by rw [lowC12]; decide))
  decide +kernel
theorem threeRow36 : Solved [(1,7),(25,6),(27,4)] := by
  apply symmetry (k := 19) (q := [(1,4),(19,7),(37,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover18 threeND18 ![2,3,1,6,4,0] (by decide +kernel)
    (by rw [lowC62]; decide))
  decide +kernel
theorem threeRow37 : Solved [(1,7),(25,7),(27,3)] := by
  apply symmetry (k := 19) (q := [(1,3),(19,7),(37,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover18 threeND18 ![2,1,0,6,5,2] (by decide +kernel)
    (by rw [lowC46]; decide))
  decide +kernel
theorem threeRow38 : Solved [(1,8),(25,5),(27,4)] := by
  apply symmetry (k := 19) (q := [(1,4),(19,8),(37,5)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover18 threeND18 ![2,3,1,7,2,1] (by decide +kernel)
    (by rw [lowC63]; decide))
  decide +kernel
theorem threeRow39 : Solved [(1,8),(25,6),(27,3)] := by
  apply symmetry (k := 19) (q := [(1,3),(19,8),(37,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover18 threeND18 ![2,1,0,7,6,0] (by decide +kernel)
    (by rw [lowC47]; decide))
  decide +kernel
theorem threeRow40 : Solved [(1,8),(25,7),(27,2)] := by
  apply symmetry (k := 19) (q := [(1,2),(19,8),(37,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover19 threeND19 ![1,0,7,6,2,0] (by decide +kernel)
    (by rw [lowC26]; decide))
  decide +kernel
theorem threeRow41 : Solved [(1,8),(25,8),(27,1)] := by
  apply symmetry (k := 19) (q := [(1,1),(19,8),(37,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover20 threeND20 ![0,7,6,5,4,3] (by decide +kernel)
    (by rw [lowC12]; decide))
  decide +kernel
theorem threeRow42 : Solved [(1,7),(25,6),(29,4)] := by
  apply symmetry (k := 53) (q := [(1,4),(45,6),(53,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover21 threeND21 ![2,3,0,5,0,0] (by decide +kernel)
    (by rw [lowC59]; decide))
  decide +kernel
theorem threeRow43 : Solved [(1,7),(25,7),(29,3)] := by
  apply symmetry (k := 53) (q := [(1,3),(45,7),(53,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover21 threeND21 ![2,1,0,6,1,0] (by decide +kernel)
    (by rw [lowC43]; decide))
  decide +kernel
theorem threeRow44 : Solved [(1,8),(25,5),(29,4)] := by
  apply symmetry (k := 53) (q := [(1,4),(45,5),(53,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover21 threeND21 ![2,3,0,4,1,0] (by decide +kernel)
    (by rw [lowC58]; decide))
  decide +kernel
theorem threeRow45 : Solved [(1,8),(25,6),(29,3)] := by
  apply symmetry (k := 53) (q := [(1,3),(45,6),(53,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover21 threeND21 ![2,1,0,5,2,0] (by decide +kernel)
    (by rw [lowC42]; decide))
  decide +kernel
theorem threeRow46 : Solved [(1,8),(25,7),(29,2)] := by
  apply symmetry (k := 53) (q := [(1,2),(45,7),(53,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover22 threeND22 ![1,0,6,3,0,0] (by decide +kernel)
    (by rw [lowC24]; decide))
  decide +kernel
theorem threeRow47 : Solved [(1,8),(25,8),(29,1)] := by
  apply symmetry (k := 53) (q := [(1,1),(45,8),(53,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover23 threeND23 ![0,7,6,5,4,3] (by decide +kernel)
    (by rw [lowC12]; decide))
  decide +kernel
theorem threeRow48 : Solved [(1,7),(31,6),(3,4)] := by
  apply symmetry (k := 43) (q := [(1,4),(43,7),(53,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover24 threeND24 ![2,3,0,5,0,0] (by decide +kernel)
    (by rw [lowC59]; decide))
  decide +kernel
theorem threeRow49 : Solved [(1,7),(31,7),(3,3)] := by
  apply symmetry (k := 43) (q := [(1,3),(43,7),(53,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover24 threeND24 ![2,1,0,6,1,0] (by decide +kernel)
    (by rw [lowC43]; decide))
  decide +kernel
theorem threeRow50 : Solved [(1,8),(31,5),(3,4)] := by
  apply symmetry (k := 43) (q := [(1,4),(43,8),(53,5)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover24 threeND24 ![2,3,0,5,0,0] (by decide +kernel)
    (by rw [lowC59]; decide))
  decide +kernel
theorem threeRow51 : Solved [(1,8),(31,6),(3,3)] := by
  apply symmetry (k := 43) (q := [(1,3),(43,8),(53,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover24 threeND24 ![2,1,0,7,0,0] (by decide +kernel)
    (by rw [lowC44]; decide))
  decide +kernel
theorem threeRow52 : Solved [(1,8),(31,7),(3,2)] := by
  apply symmetry (k := 43) (q := [(1,2),(43,8),(53,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover25 threeND25 ![1,0,7,4,0,0] (by decide +kernel)
    (by rw [lowC41]; decide))
  decide +kernel
theorem threeRow53 : Solved [(1,8),(31,8),(3,1)] := by
  apply symmetry (k := 43) (q := [(1,1),(43,8),(53,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover26 threeND26 ![0,7,5,1,0,0] (by decide +kernel)
    (by rw [lowC23]; decide))
  decide +kernel
theorem threeRow54 : Solved [(1,7),(31,6),(35,4)] := by
  apply symmetry (k := 11) (q := [(1,4),(11,7),(43,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover27 threeND27 ![2,3,0,5,0,0] (by decide +kernel)
    (by rw [lowC59]; decide))
  decide +kernel
theorem threeRow55 : Solved [(1,7),(31,7),(35,3)] := by
  apply symmetry (k := 11) (q := [(1,3),(11,7),(43,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover27 threeND27 ![2,1,0,6,1,0] (by decide +kernel)
    (by rw [lowC43]; decide))
  decide +kernel
theorem threeRow56 : Solved [(1,8),(31,5),(35,4)] := by
  apply symmetry (k := 11) (q := [(1,4),(11,8),(43,5)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover27 threeND27 ![2,3,0,5,0,0] (by decide +kernel)
    (by rw [lowC59]; decide))
  decide +kernel
theorem threeRow57 : Solved [(1,8),(31,6),(35,3)] := by
  apply symmetry (k := 11) (q := [(1,3),(11,8),(43,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover27 threeND27 ![2,1,0,7,0,0] (by decide +kernel)
    (by rw [lowC44]; decide))
  decide +kernel
theorem threeRow58 : Solved [(1,8),(31,7),(35,2)] := by
  apply symmetry (k := 11) (q := [(1,2),(11,8),(43,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover28 threeND28 ![1,0,6,3,0,0] (by decide +kernel)
    (by rw [lowC24]; decide))
  decide +kernel
theorem threeRow59 : Solved [(1,8),(31,8),(35,1)] := by
  apply symmetry (k := 11) (q := [(1,1),(11,8),(43,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover29 threeND29 ![0,7,6,5,4,3] (by decide +kernel)
    (by rw [lowC12]; decide))
  decide +kernel
theorem threeRow60 : Solved [(1,7),(33,6),(3,4)] := by
  apply symmetry (k := 43) (q := [(1,4),(11,6),(43,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover27 threeND27 ![2,3,0,5,0,0] (by decide +kernel)
    (by rw [lowC59]; decide))
  decide +kernel
theorem threeRow61 : Solved [(1,7),(33,7),(3,3)] := by
  apply symmetry (k := 43) (q := [(1,3),(11,7),(43,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover27 threeND27 ![2,1,0,6,1,0] (by decide +kernel)
    (by rw [lowC43]; decide))
  decide +kernel
theorem threeRow62 : Solved [(1,8),(33,5),(3,4)] := by
  apply symmetry (k := 43) (q := [(1,4),(11,5),(43,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover27 threeND27 ![2,3,0,4,1,0] (by decide +kernel)
    (by rw [lowC58]; decide))
  decide +kernel
theorem threeRow63 : Solved [(1,8),(33,6),(3,3)] := by
  apply symmetry (k := 43) (q := [(1,3),(11,6),(43,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover27 threeND27 ![2,1,0,5,2,0] (by decide +kernel)
    (by rw [lowC42]; decide))
  decide +kernel
theorem threeRow64 : Solved [(1,8),(33,7),(3,2)] := by
  apply symmetry (k := 43) (q := [(1,2),(11,7),(43,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover28 threeND28 ![1,0,6,3,0,0] (by decide +kernel)
    (by rw [lowC24]; decide))
  decide +kernel
theorem threeRow65 : Solved [(1,8),(33,8),(3,1)] := by
  apply symmetry (k := 43) (q := [(1,1),(11,8),(43,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover29 threeND29 ![0,7,6,5,4,3] (by decide +kernel)
    (by rw [lowC12]; decide))
  decide +kernel
theorem threeRow66 : Solved [(1,7),(33,6),(29,4)] := by
  apply symmetry (k := 53) (q := [(1,4),(43,6),(53,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover24 threeND24 ![2,3,0,5,0,0] (by decide +kernel)
    (by rw [lowC59]; decide))
  decide +kernel
theorem threeRow67 : Solved [(1,7),(33,7),(29,3)] := by
  apply symmetry (k := 53) (q := [(1,3),(43,7),(53,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover24 threeND24 ![2,1,0,6,1,0] (by decide +kernel)
    (by rw [lowC43]; decide))
  decide +kernel
theorem threeRow68 : Solved [(1,8),(33,5),(29,4)] := by
  apply symmetry (k := 53) (q := [(1,4),(43,5),(53,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover24 threeND24 ![2,3,0,4,1,0] (by decide +kernel)
    (by rw [lowC58]; decide))
  decide +kernel
theorem threeRow69 : Solved [(1,8),(33,6),(29,3)] := by
  apply symmetry (k := 53) (q := [(1,3),(43,6),(53,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover24 threeND24 ![2,1,0,5,2,0] (by decide +kernel)
    (by rw [lowC42]; decide))
  decide +kernel
theorem threeRow70 : Solved [(1,8),(33,7),(29,2)] := by
  apply symmetry (k := 53) (q := [(1,2),(43,7),(53,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover25 threeND25 ![1,0,6,4,1,0] (by decide +kernel)
    (by rw [lowC40]; decide))
  decide +kernel
theorem threeRow71 : Solved [(1,8),(33,8),(29,1)] := by
  apply symmetry (k := 53) (q := [(1,1),(43,8),(53,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover26 threeND26 ![0,7,5,1,0,0] (by decide +kernel)
    (by rw [lowC23]; decide))
  decide +kernel
theorem threeRow72 : Solved [(1,7),(41,6),(37,4)] := by
  apply symmetry (k := 45) (q := [(1,4),(45,7),(53,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover21 threeND21 ![2,3,0,5,0,0] (by decide +kernel)
    (by rw [lowC59]; decide))
  decide +kernel
theorem threeRow73 : Solved [(1,7),(41,7),(37,3)] := by
  apply symmetry (k := 45) (q := [(1,3),(45,7),(53,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover21 threeND21 ![2,1,0,6,1,0] (by decide +kernel)
    (by rw [lowC43]; decide))
  decide +kernel
theorem threeRow74 : Solved [(1,8),(41,5),(37,4)] := by
  apply symmetry (k := 45) (q := [(1,4),(45,8),(53,5)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover21 threeND21 ![2,3,0,5,0,0] (by decide +kernel)
    (by rw [lowC59]; decide))
  decide +kernel
theorem threeRow75 : Solved [(1,8),(41,6),(37,3)] := by
  apply symmetry (k := 45) (q := [(1,3),(45,8),(53,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover21 threeND21 ![2,1,0,7,0,0] (by decide +kernel)
    (by rw [lowC44]; decide))
  decide +kernel
theorem threeRow76 : Solved [(1,8),(41,7),(37,2)] := by
  apply symmetry (k := 45) (q := [(1,2),(45,8),(53,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover22 threeND22 ![1,0,6,3,0,0] (by decide +kernel)
    (by rw [lowC24]; decide))
  decide +kernel
theorem threeRow77 : Solved [(1,8),(41,8),(37,1)] := by
  apply symmetry (k := 45) (q := [(1,1),(45,8),(53,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover23 threeND23 ![0,7,6,5,4,3] (by decide +kernel)
    (by rw [lowC12]; decide))
  decide +kernel
theorem threeRow78 : Solved [(1,7),(41,6),(45,4)] := by
  apply symmetry (k := 37) (q := [(1,4),(19,6),(37,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover18 threeND18 ![2,3,1,5,4,1] (by decide +kernel)
    (by rw [lowC61]; decide))
  decide +kernel
theorem threeRow79 : Solved [(1,7),(41,7),(45,3)] := by
  apply symmetry (k := 37) (q := [(1,3),(19,7),(37,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover18 threeND18 ![2,1,0,6,5,2] (by decide +kernel)
    (by rw [lowC46]; decide))
  decide +kernel
theorem threeRow80 : Solved [(1,8),(41,5),(45,4)] := by
  apply symmetry (k := 37) (q := [(1,4),(19,5),(37,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover18 threeND18 ![2,3,1,4,3,3] (by decide +kernel)
    (by rw [lowC60]; decide))
  decide +kernel
theorem threeRow81 : Solved [(1,8),(41,6),(45,3)] := by
  apply symmetry (k := 37) (q := [(1,3),(19,6),(37,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover18 threeND18 ![2,1,0,5,4,4] (by decide +kernel)
    (by rw [lowC45]; decide))
  decide +kernel
theorem threeRow82 : Solved [(1,8),(41,7),(45,2)] := by
  apply symmetry (k := 37) (q := [(1,2),(19,7),(37,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover19 threeND19 ![1,0,6,5,3,1] (by decide +kernel)
    (by rw [lowC25]; decide))
  decide +kernel
theorem threeRow83 : Solved [(1,8),(41,8),(45,1)] := by
  apply symmetry (k := 37) (q := [(1,1),(19,8),(37,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover20 threeND20 ![0,7,6,5,4,3] (by decide +kernel)
    (by rw [lowC12]; decide))
  decide +kernel
theorem threeRow84 : Solved [(1,7),(43,6),(3,4)] := by
  apply symmetry (k := 43) (q := [(1,4),(43,7),(57,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover6 threeND6 ![2,3,0,5,0,0] (by decide +kernel)
    (by rw [lowC59]; decide))
  decide +kernel
theorem threeRow85 : Solved [(1,7),(43,7),(3,3)] := by
  apply symmetry (k := 43) (q := [(1,3),(43,7),(57,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover6 threeND6 ![2,1,0,6,1,0] (by decide +kernel)
    (by rw [lowC43]; decide))
  decide +kernel
theorem threeRow86 : Solved [(1,8),(43,5),(3,4)] := by
  apply symmetry (k := 43) (q := [(1,4),(43,8),(57,5)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover6 threeND6 ![2,3,0,5,0,0] (by decide +kernel)
    (by rw [lowC59]; decide))
  decide +kernel
theorem threeRow87 : Solved [(1,8),(43,6),(3,3)] := by
  apply symmetry (k := 43) (q := [(1,3),(43,8),(57,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover6 threeND6 ![2,1,0,7,0,0] (by decide +kernel)
    (by rw [lowC44]; decide))
  decide +kernel
theorem threeRow88 : Solved [(1,8),(43,7),(3,2)] := by
  apply symmetry (k := 43) (q := [(1,2),(43,8),(57,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover7 threeND7 ![1,0,7,4,0,0] (by decide +kernel)
    (by rw [lowC41]; decide))
  decide +kernel
theorem threeRow89 : Solved [(1,8),(43,8),(3,1)] := by
  apply symmetry (k := 43) (q := [(1,1),(43,8),(57,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover8 threeND8 ![0,7,5,1,0,0] (by decide +kernel)
    (by rw [lowC23]; decide))
  decide +kernel
theorem threeRow90 : Solved [(1,7),(43,6),(39,4)] := by
  apply symmetry (k := 23) (q := [(1,4),(23,7),(35,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover9 threeND9 ![2,3,0,5,0,0] (by decide +kernel)
    (by rw [lowC59]; decide))
  decide +kernel
theorem threeRow91 : Solved [(1,7),(43,7),(39,3)] := by
  apply symmetry (k := 23) (q := [(1,3),(23,7),(35,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover9 threeND9 ![2,1,0,6,1,0] (by decide +kernel)
    (by rw [lowC43]; decide))
  decide +kernel
theorem threeRow92 : Solved [(1,8),(43,5),(39,4)] := by
  apply symmetry (k := 23) (q := [(1,4),(23,8),(35,5)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover9 threeND9 ![2,3,0,5,0,0] (by decide +kernel)
    (by rw [lowC59]; decide))
  decide +kernel
theorem threeRow93 : Solved [(1,8),(43,6),(39,3)] := by
  apply symmetry (k := 23) (q := [(1,3),(23,8),(35,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover9 threeND9 ![2,1,0,7,0,0] (by decide +kernel)
    (by rw [lowC44]; decide))
  decide +kernel
theorem threeRow94 : Solved [(1,8),(43,7),(39,2)] := by
  apply symmetry (k := 23) (q := [(1,2),(23,8),(35,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover10 threeND10 ![1,0,6,3,0,0] (by decide +kernel)
    (by rw [lowC24]; decide))
  decide +kernel
theorem threeRow95 : Solved [(1,8),(43,8),(39,1)] := by
  apply symmetry (k := 23) (q := [(1,1),(23,8),(35,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover11 threeND11 ![0,7,6,5,4,3] (by decide +kernel)
    (by rw [lowC12]; decide))
  decide +kernel
theorem threeRow96 : Solved [(1,7),(43,6),(41,4)] := by
  apply symmetry (k := 25) (q := [(1,4),(25,7),(51,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover0 threeND0 ![2,3,1,6,4,0] (by decide +kernel)
    (by rw [lowC66]; decide))
  decide +kernel
theorem threeRow97 : Solved [(1,7),(43,7),(41,3)] := by
  apply symmetry (k := 25) (q := [(1,3),(25,7),(51,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover0 threeND0 ![2,1,0,6,5,2] (by decide +kernel)
    (by rw [lowC49]; decide))
  decide +kernel
theorem threeRow98 : Solved [(1,8),(43,5),(41,4)] := by
  apply symmetry (k := 25) (q := [(1,4),(25,8),(51,5)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover0 threeND0 ![2,3,1,7,2,1] (by decide +kernel)
    (by rw [lowC67]; decide))
  decide +kernel
theorem threeRow99 : Solved [(1,8),(43,6),(41,3)] := by
  apply symmetry (k := 25) (q := [(1,3),(25,8),(51,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover0 threeND0 ![2,1,0,7,6,0] (by decide +kernel)
    (by rw [lowC50]; decide))
  decide +kernel
theorem threeRow100 : Solved [(1,8),(43,7),(41,2)] := by
  apply symmetry (k := 25) (q := [(1,2),(25,8),(51,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover1 threeND1 ![1,0,7,5,3,1] (by decide +kernel)
    (by rw [lowC35]; decide))
  decide +kernel
theorem threeRow101 : Solved [(1,8),(43,8),(41,1)] := by
  apply symmetry (k := 25) (q := [(1,1),(25,8),(51,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover2 threeND2 ![0,7,6,5,4,3] (by decide +kernel)
    (by rw [lowC12]; decide))
  decide +kernel
theorem threeRow102 : Solved [(1,7),(43,6),(45,4)] := by
  apply symmetry (k := 37) (q := [(1,4),(37,7),(55,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover3 threeND3 ![2,3,1,6,4,0] (by decide +kernel)
    (by rw [lowC71]; decide))
  decide +kernel
theorem threeRow103 : Solved [(1,7),(43,7),(45,3)] := by
  apply symmetry (k := 37) (q := [(1,3),(37,7),(55,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover3 threeND3 ![2,1,0,6,5,2] (by decide +kernel)
    (by rw [lowC55]; decide))
  decide +kernel
theorem threeRow104 : Solved [(1,8),(43,5),(45,4)] := by
  apply symmetry (k := 37) (q := [(1,4),(37,8),(55,5)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover3 threeND3 ![2,3,1,7,2,1] (by decide +kernel)
    (by rw [lowC72]; decide))
  decide +kernel
theorem threeRow105 : Solved [(1,8),(43,6),(45,3)] := by
  apply symmetry (k := 37) (q := [(1,3),(37,8),(55,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover3 threeND3 ![2,1,0,7,6,0] (by decide +kernel)
    (by rw [lowC56]; decide))
  decide +kernel
theorem threeRow106 : Solved [(1,8),(43,7),(45,2)] := by
  apply symmetry (k := 37) (q := [(1,2),(37,8),(55,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover4 threeND4 ![1,0,7,6,2,0] (by decide +kernel)
    (by rw [lowC37]; decide))
  decide +kernel
theorem threeRow107 : Solved [(1,8),(43,8),(45,1)] := by
  apply symmetry (k := 37) (q := [(1,1),(37,8),(55,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover5 threeND5 ![0,7,6,5,4,3] (by decide +kernel)
    (by rw [lowC12]; decide))
  decide +kernel
theorem threeRow108 : Solved [(1,7),(43,6),(47,4)] := by
  apply symmetry (k := 49) (q := [(1,4),(49,7),(59,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover12 threeND12 ![2,3,0,5,0,0] (by decide +kernel)
    (by rw [lowC59]; decide))
  decide +kernel
theorem threeRow109 : Solved [(1,7),(43,7),(47,3)] := by
  apply symmetry (k := 49) (q := [(1,3),(49,7),(59,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover12 threeND12 ![2,1,0,6,1,0] (by decide +kernel)
    (by rw [lowC43]; decide))
  decide +kernel
theorem threeRow110 : Solved [(1,8),(43,5),(47,4)] := by
  apply symmetry (k := 49) (q := [(1,4),(49,8),(59,5)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover12 threeND12 ![2,3,0,5,0,0] (by decide +kernel)
    (by rw [lowC59]; decide))
  decide +kernel
theorem threeRow111 : Solved [(1,8),(43,6),(47,3)] := by
  apply symmetry (k := 49) (q := [(1,3),(49,8),(59,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover12 threeND12 ![2,1,0,7,0,0] (by decide +kernel)
    (by rw [lowC44]; decide))
  decide +kernel
theorem threeRow112 : Solved [(1,8),(43,7),(47,2)] := by
  apply symmetry (k := 49) (q := [(1,2),(49,8),(59,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover13 threeND13 ![1,0,6,3,0,0] (by decide +kernel)
    (by rw [lowC24]; decide))
  decide +kernel
theorem threeRow113 : Solved [(1,8),(43,8),(47,1)] := by
  apply symmetry (k := 49) (q := [(1,1),(49,8),(59,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover14 threeND14 ![0,7,6,5,4,3] (by decide +kernel)
    (by rw [lowC12]; decide))
  decide +kernel
theorem threeRow114 : Solved [(1,7),(51,6),(53,4)] := by
  apply symmetry (k := 29) (q := [(1,4),(29,7),(57,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover15 threeND15 ![2,3,1,6,4,0] (by decide +kernel)
    (by rw [lowC62]; decide))
  decide +kernel
theorem threeRow115 : Solved [(1,7),(51,7),(53,3)] := by
  apply symmetry (k := 29) (q := [(1,3),(29,7),(57,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover15 threeND15 ![2,1,0,6,5,2] (by decide +kernel)
    (by rw [lowC46]; decide))
  decide +kernel
theorem threeRow116 : Solved [(1,8),(51,5),(53,4)] := by
  apply symmetry (k := 29) (q := [(1,4),(29,8),(57,5)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover15 threeND15 ![2,3,1,7,2,1] (by decide +kernel)
    (by rw [lowC63]; decide))
  decide +kernel
theorem threeRow117 : Solved [(1,8),(51,6),(53,3)] := by
  apply symmetry (k := 29) (q := [(1,3),(29,8),(57,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover15 threeND15 ![2,1,0,7,6,0] (by decide +kernel)
    (by rw [lowC47]; decide))
  decide +kernel
theorem threeRow118 : Solved [(1,8),(51,7),(53,2)] := by
  apply symmetry (k := 29) (q := [(1,2),(29,8),(57,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover16 threeND16 ![1,0,7,6,2,0] (by decide +kernel)
    (by rw [lowC26]; decide))
  decide +kernel
theorem threeRow119 : Solved [(1,8),(51,8),(53,1)] := by
  apply symmetry (k := 29) (q := [(1,1),(29,8),(57,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover17 threeND17 ![0,7,6,5,4,3] (by decide +kernel)
    (by rw [lowC12]; decide))
  decide +kernel
theorem threeRow120 : Solved [(1,7),(63,6),(3,4)] := by
  apply symmetry (k := 43) (q := [(1,4),(21,6),(43,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover30 threeND30 ![2,3,1,5,4,1] (by decide +kernel)
    (by rw [lowC65]; decide))
  decide +kernel
theorem threeRow121 : Solved [(1,7),(63,7),(3,3)] := by
  apply symmetry (k := 43) (q := [(1,3),(21,7),(43,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover30 threeND30 ![2,1,0,6,5,2] (by decide +kernel)
    (by rw [lowC49]; decide))
  decide +kernel
theorem threeRow122 : Solved [(1,8),(63,5),(3,4)] := by
  apply symmetry (k := 43) (q := [(1,4),(21,5),(43,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover30 threeND30 ![2,3,1,4,3,3] (by decide +kernel)
    (by rw [lowC64]; decide))
  decide +kernel
theorem threeRow123 : Solved [(1,8),(63,6),(3,3)] := by
  apply symmetry (k := 43) (q := [(1,3),(21,6),(43,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover30 threeND30 ![2,1,0,5,4,4] (by decide +kernel)
    (by rw [lowC48]; decide))
  decide +kernel
theorem threeRow124 : Solved [(1,8),(63,7),(3,2)] := by
  apply symmetry (k := 43) (q := [(1,2),(21,7),(43,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover31 threeND31 ![1,0,6,5,3,1] (by decide +kernel)
    (by rw [lowC27]; decide))
  decide +kernel
theorem threeRow125 : Solved [(1,8),(63,8),(3,1)] := by
  apply symmetry (k := 43) (q := [(1,1),(21,8),(43,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover32 threeND32 ![0,7,6,5,4,3] (by decide +kernel)
    (by rw [lowC12]; decide))
  decide +kernel
theorem threeRow126 : Solved [(1,7),(63,6),(61,4)] := by
  apply symmetry (k := 21) (q := [(1,4),(21,7),(43,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover30 threeND30 ![2,3,1,6,4,0] (by decide +kernel)
    (by rw [lowC66]; decide))
  decide +kernel
theorem threeRow127 : Solved [(1,7),(63,7),(61,3)] := by
  apply symmetry (k := 21) (q := [(1,3),(21,7),(43,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover30 threeND30 ![2,1,0,6,5,2] (by decide +kernel)
    (by rw [lowC49]; decide))
  decide +kernel
theorem threeRow128 : Solved [(1,8),(63,5),(61,4)] := by
  apply symmetry (k := 21) (q := [(1,4),(21,8),(43,5)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover30 threeND30 ![2,3,1,7,2,1] (by decide +kernel)
    (by rw [lowC67]; decide))
  decide +kernel
theorem threeRow129 : Solved [(1,8),(63,6),(61,3)] := by
  apply symmetry (k := 21) (q := [(1,3),(21,8),(43,6)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover30 threeND30 ![2,1,0,7,6,0] (by decide +kernel)
    (by rw [lowC50]; decide))
  decide +kernel
theorem threeRow130 : Solved [(1,8),(63,7),(61,2)] := by
  apply symmetry (k := 21) (q := [(1,2),(21,8),(43,7)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover31 threeND31 ![1,0,7,4,3,1] (by decide +kernel)
    (by rw [lowC28]; decide))
  decide +kernel
theorem threeRow131 : Solved [(1,8),(63,8),(61,1)] := by
  apply symmetry (k := 21) (q := [(1,1),(21,8),(43,8)])
  · unfold Transforms MapsClass
    decide +kernel
  apply solveProfile (useNat threeCover32 threeND32 ![0,7,6,5,4,3] (by decide +kernel)
    (by rw [lowC12]; decide))
  decide +kernel
def threeCounts : List (ℕ × ℕ × ℕ) := [(7,6,4),(7,7,3),(8,5,4),(8,6,3),(8,7,2),(8,8,1)]
def threeTable : List Profile := hardPairs.flatMap fun xy =>
  threeCounts.map fun abc => [(1,abc.1),(xy.1,abc.2.1),(xy.2,abc.2.2)]
theorem threeSolved : AllSolved threeTable := by
  simp only [threeTable,threeCounts,hardPairs,List.flatMap_cons,List.flatMap_nil,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  apply addSolved threeRow0
  apply addSolved threeRow1
  apply addSolved threeRow2
  apply addSolved threeRow3
  apply addSolved threeRow4
  apply addSolved threeRow5
  apply addSolved threeRow6
  apply addSolved threeRow7
  apply addSolved threeRow8
  apply addSolved threeRow9
  apply addSolved threeRow10
  apply addSolved threeRow11
  apply addSolved threeRow12
  apply addSolved threeRow13
  apply addSolved threeRow14
  apply addSolved threeRow15
  apply addSolved threeRow16
  apply addSolved threeRow17
  apply addSolved threeRow18
  apply addSolved threeRow19
  apply addSolved threeRow20
  apply addSolved threeRow21
  apply addSolved threeRow22
  apply addSolved threeRow23
  apply addSolved threeRow24
  apply addSolved threeRow25
  apply addSolved threeRow26
  apply addSolved threeRow27
  apply addSolved threeRow28
  apply addSolved threeRow29
  apply addSolved threeRow30
  apply addSolved threeRow31
  apply addSolved threeRow32
  apply addSolved threeRow33
  apply addSolved threeRow34
  apply addSolved threeRow35
  apply addSolved threeRow36
  apply addSolved threeRow37
  apply addSolved threeRow38
  apply addSolved threeRow39
  apply addSolved threeRow40
  apply addSolved threeRow41
  apply addSolved threeRow42
  apply addSolved threeRow43
  apply addSolved threeRow44
  apply addSolved threeRow45
  apply addSolved threeRow46
  apply addSolved threeRow47
  apply addSolved threeRow48
  apply addSolved threeRow49
  apply addSolved threeRow50
  apply addSolved threeRow51
  apply addSolved threeRow52
  apply addSolved threeRow53
  apply addSolved threeRow54
  apply addSolved threeRow55
  apply addSolved threeRow56
  apply addSolved threeRow57
  apply addSolved threeRow58
  apply addSolved threeRow59
  apply addSolved threeRow60
  apply addSolved threeRow61
  apply addSolved threeRow62
  apply addSolved threeRow63
  apply addSolved threeRow64
  apply addSolved threeRow65
  apply addSolved threeRow66
  apply addSolved threeRow67
  apply addSolved threeRow68
  apply addSolved threeRow69
  apply addSolved threeRow70
  apply addSolved threeRow71
  apply addSolved threeRow72
  apply addSolved threeRow73
  apply addSolved threeRow74
  apply addSolved threeRow75
  apply addSolved threeRow76
  apply addSolved threeRow77
  apply addSolved threeRow78
  apply addSolved threeRow79
  apply addSolved threeRow80
  apply addSolved threeRow81
  apply addSolved threeRow82
  apply addSolved threeRow83
  apply addSolved threeRow84
  apply addSolved threeRow85
  apply addSolved threeRow86
  apply addSolved threeRow87
  apply addSolved threeRow88
  apply addSolved threeRow89
  apply addSolved threeRow90
  apply addSolved threeRow91
  apply addSolved threeRow92
  apply addSolved threeRow93
  apply addSolved threeRow94
  apply addSolved threeRow95
  apply addSolved threeRow96
  apply addSolved threeRow97
  apply addSolved threeRow98
  apply addSolved threeRow99
  apply addSolved threeRow100
  apply addSolved threeRow101
  apply addSolved threeRow102
  apply addSolved threeRow103
  apply addSolved threeRow104
  apply addSolved threeRow105
  apply addSolved threeRow106
  apply addSolved threeRow107
  apply addSolved threeRow108
  apply addSolved threeRow109
  apply addSolved threeRow110
  apply addSolved threeRow111
  apply addSolved threeRow112
  apply addSolved threeRow113
  apply addSolved threeRow114
  apply addSolved threeRow115
  apply addSolved threeRow116
  apply addSolved threeRow117
  apply addSolved threeRow118
  apply addSolved threeRow119
  apply addSolved threeRow120
  apply addSolved threeRow121
  apply addSolved threeRow122
  apply addSolved threeRow123
  apply addSolved threeRow124
  apply addSolved threeRow125
  apply addSolved threeRow126
  apply addSolved threeRow127
  apply addSolved threeRow128
  apply addSolved threeRow129
  apply addSolved threeRow130
  apply addSolved threeRow131
  exact nilSolved
#print axioms threeSolved
end H17Proof
