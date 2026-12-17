import Certificate
import HighChecks
open H17Proof
set_option maxHeartbeats 4000000
theorem witness0 : Sufficient ![1,11,13,23,25,57] ![1,1,1,1,0,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,1,0,-1,0],![0,1,-1,-1,1,0],![1,-1,-1,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff0]; decide
theorem witness1 : Sufficient ![1,11,13,35,37,57] ![1,1,1,0,0,0] := by
  apply certify _ _ [![1,0,0,-1,-1,-1],![0,1,-1,-1,1,0],![1,1,-1,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff1]; decide
theorem witness2 : Sufficient ![1,11,13,35,45,57] ![1,1,1,0,0,1] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![1,1,0,0,1,-1],![1,0,-1,0,-1,1],![1,-1,-1,1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff2]; decide
theorem witness3 : Sufficient ![1,11,13,25,27,63] ![1,0,1,1,1,0] := by
  apply certify _ _ [![1,1,1,-1,0,0],![0,1,-1,-1,1,0],![0,1,0,1,1,-1],![0,0,1,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff3]; decide
theorem witness4 : Sufficient ![1,11,21,23,31,53] ![1,0,1,0,1,1] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![1,0,1,0,1,-1],![1,0,0,-1,-1,1],![0,0,1,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff4]; decide
theorem witness5 : Sufficient ![1,11,21,31,33,41] ![1,1,1,1,0,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,1,0,-1,0],![1,-1,0,-1,0,1],![0,1,-1,-1,0,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff5]; decide
theorem witness6 : Sufficient ![1,11,21,31,43,55] ![1,1,0,1,1,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,0,1,-1,0],![1,1,0,0,1,-1],![1,0,0,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff6]; decide
theorem witness7 : Sufficient ![1,13,15,25,27,63] ![1,1,0,0,1,0] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![0,1,-1,-1,1,0],![0,1,0,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff7]; decide
theorem witness8 : Sufficient ![1,13,27,29,31,57] ![0,1,1,0,0,1] := by
  apply certify _ _ [![1,0,1,1,0,-1],![1,0,-1,0,-1,1],![0,1,1,0,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff8]; decide
theorem witness9 : Sufficient ![1,13,27,41,43,55] ![1,1,0,1,1,0] := by
  apply certify _ _ [![1,1,1,-1,0,0],![1,1,0,1,0,-1],![1,-1,0,0,-1,1],![0,1,-1,-1,0,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff9]; decide
theorem witness10 : Sufficient ![1,13,15,41,43,59] ![1,0,1,1,1,0] := by
  apply certify _ _ [![1,0,1,0,1,-1],![0,1,-1,-1,1,0],![0,1,1,1,0,1],![0,0,1,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff10]; decide
theorem witness11 : Sufficient ![1,13,25,27,49,51] ![1,0,0,1,0,1] := by
  apply certify _ _ [![1,0,-1,-1,0,1],![1,0,0,1,1,1],![0,0,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff11]; decide
theorem witness12 : Sufficient ![1,13,25,27,51,53] ![1,0,1,1,1,0] := by
  apply certify _ _ [![1,0,-1,-1,1,0],![1,0,1,1,0,-1],![1,0,-1,0,-1,-1],![0,0,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff12]; decide
theorem witness13 : Sufficient ![1,15,35,53,55,57] ![1,0,1,0,0,1] := by
  apply certify _ _ [![1,1,0,0,1,1],![0,1,-1,-1,-1,0],![1,1,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff13]; decide
theorem witness14 : Sufficient ![1,17,21,35,37,57] ![1,1,0,0,1,1] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![1,0,1,1,0,-1],![1,0,-1,0,-1,1],![1,0,0,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff14]; decide
theorem witness15 : Sufficient ![1,35,39,53,55,57] ![1,1,0,1,0,1] := by
  apply certify _ _ [![1,1,1,1,0,0],![1,-1,-1,0,-1,0],![0,1,-1,-1,0,1],![1,-1,-1,-1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff15]; decide
theorem witness16 : Sufficient ![1,19,21,23,25,63] ![0,1,1,1,0,0] := by
  apply certify _ _ [![0,1,-1,-1,1,0],![0,1,1,1,0,-1],![0,1,1,0,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff16]; decide
theorem witness17 : Sufficient ![1,19,21,23,39,45] ![0,1,1,1,0,0] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![1,0,1,1,0,-1],![0,0,1,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff17]; decide
theorem witness18 : Sufficient ![1,19,21,23,61,63] ![0,1,1,1,0,1] := by
  apply certify _ _ [![0,1,1,1,0,-1],![0,1,-1,0,-1,1],![0,1,0,-1,-1,-1],![0,0,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff18]; decide
theorem witness19 : Sufficient ![1,3,19,41,43,45] ![1,0,0,1,1,1] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![1,1,0,1,0,-1],![1,-1,0,0,-1,1],![1,0,0,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff19]; decide
theorem witness20 : Sufficient ![1,3,21,23,25,53] ![1,1,0,0,1,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,1,0,-1,0],![1,-1,0,-1,1,0]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff20]; decide
theorem witness21 : Sufficient ![3,23,25,29,49,53] ![1,0,1,0,1,1] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![1,1,0,0,1,1],![1,0,0,-1,-1,-1],![0,0,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff21]; decide
theorem witness22 : Sufficient ![3,23,25,27,49,55] ![1,1,1,1,0,0] := by
  apply certify _ _ [![1,0,-1,-1,1,0],![1,0,1,1,0,-1],![1,0,0,-1,-1,-1],![1,1,1,-1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff22]; decide
theorem witness23 : Sufficient ![1,3,27,29,31,63] ![1,1,0,1,1,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,1,0,-1,0],![1,-1,0,-1,1,0],![0,1,0,1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff23]; decide
theorem witness24 : Sufficient ![1,3,29,31,37,61] ![1,0,1,1,0,1] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,0,1,1,0,-1],![1,0,1,0,1,1],![1,0,0,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff24]; decide
theorem witness25 : Sufficient ![1,3,29,31,35,59] ![1,1,1,1,0,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,0,1,-1,0],![1,0,-1,-1,0,1],![0,1,0,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff25]; decide
theorem witness26 : Sufficient ![1,3,5,29,61,63] ![1,1,0,0,1,1] := by
  apply certify _ _ [![1,1,0,0,1,1],![1,-1,0,0,-1,1],![1,0,-1,0,-1,-1],![0,1,-1,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff26]; decide
theorem witness27 : Sufficient ![1,3,5,35,41,47] ![1,0,1,0,1,0] := by
  apply certify _ _ [![1,0,1,1,-1,0],![1,0,1,0,1,-1],![0,0,1,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff27]; decide
theorem witness28 : Sufficient ![1,3,5,37,39,47] ![1,1,1,0,1,0] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![0,1,-1,-1,1,0],![0,1,1,0,1,-1],![0,0,1,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff28]; decide
theorem witness29 : Sufficient ![1,3,5,39,45,49] ![1,1,1,0,1,0] := by
  apply certify _ _ [![1,1,0,0,1,-1],![1,0,1,1,-1,0],![1,0,-1,0,-1,1],![0,0,1,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff29]; decide
theorem witness30 : Sufficient ![1,3,5,7,11,57] ![1,0,1,1,0,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,0,1,-1,0],![1,0,-1,-1,1,0]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff30]; decide
theorem witness31 : Sufficient ![1,5,7,53,57,61] ![1,1,1,0,0,0] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![1,-1,0,0,-1,1],![1,0,1,1,0,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff31]; decide
theorem witness32 : Sufficient ![1,3,7,55,57,59] ![1,1,1,0,0,1] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![1,1,0,1,0,-1],![1,-1,0,0,-1,1],![0,1,-1,-1,0,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff32]; decide
theorem witness33 : Sufficient ![1,7,11,13,15,17] ![0,1,1,1,1,0] := by
  apply certify _ _ [![1,-1,-1,0,0,1],![0,1,-1,-1,0,1],![0,0,1,-1,-1,1],![1,1,1,1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff33]; decide
theorem witness34 : Sufficient ![1,7,11,13,15,19] ![1,0,1,1,1,0] := by
  apply certify _ _ [![1,1,1,0,0,-1],![1,-1,0,-1,0,1],![0,1,-1,0,-1,1],![1,-1,-1,1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff34]; decide
theorem witness35 : Sufficient ![1,5,9,11,13,23] ![1,0,0,1,1,0] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![1,0,1,0,1,-1],![1,0,0,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff35]; decide
theorem witness36 : Sufficient ![1,3,5,7,9,57] ![1,1,1,1,0,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,1,0,-1,0],![1,-1,0,-1,1,0],![0,1,-1,-1,1,0]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff36]; decide
theorem witness37 : Sufficient ![1,7,9,17,35,59] ![1,0,1,1,0,0] := by
  apply certify _ _ [![1,1,1,-1,0,0],![0,1,0,1,1,-1],![1,1,1,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff37]; decide
theorem witness38 : Sufficient ![1,9,11,19,21,49] ![0,1,1,1,0,1] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,1,0,-1,0],![0,1,-1,-1,1,0],![0,1,0,1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff38]; decide
theorem witness39 : Sufficient ![1,9,11,19,31,49] ![1,0,1,1,0,1] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,0,1,1,-1,0],![1,0,0,-1,-1,1],![1,1,-1,1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff39]; decide
theorem witness40 : Sufficient ![1,9,11,29,51,59] ![1,0,1,1,0,0] := by
  apply certify _ _ [![1,-1,0,0,-1,1],![0,0,1,-1,-1,-1],![1,1,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff40]; decide
theorem witness41 : Sufficient ![1,9,11,21,31,63] ![1,0,1,1,1,0] := by
  apply certify _ _ [![1,1,1,-1,0,0],![1,1,0,1,-1,0],![1,0,-1,-1,1,0],![0,0,1,1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff41]; decide
theorem witness42 : Sufficient ![1,9,17,19,27,63] ![0,1,0,1,1,1] := by
  apply certify _ _ [![1,1,1,0,-1,0],![1,-1,0,-1,1,0],![0,1,-1,-1,1,0],![0,0,1,1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff42]; decide
theorem witness43 : Sufficient ![1,9,17,33,35,59] ![1,1,0,0,1,1] := by
  apply certify _ _ [![1,0,0,1,1,1],![0,1,1,1,0,-1],![0,1,0,-1,-1,1],![1,-1,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff43]; decide
theorem witness44 : Sufficient ![1,9,17,35,59,61] ![1,0,1,1,1,0] := by
  apply certify _ _ [![1,-1,0,0,-1,-1],![0,1,1,1,0,-1],![0,1,-1,0,-1,-1],![1,1,1,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff44]; decide
theorem witness45 : Sufficient ![1,9,19,29,37,45] ![1,1,1,0,0,0] := by
  apply certify _ _ [![1,1,1,-1,0,0],![1,-1,0,-1,1,0],![1,-1,0,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff45]; decide
theorem witness46 : Sufficient ![1,9,19,35,37,55] ![1,0,1,0,0,1] := by
  apply certify _ _ [![1,0,1,1,0,-1],![1,0,-1,0,-1,1],![1,0,0,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff46]; decide
theorem witness47 : Sufficient ![1,9,19,37,45,47] ![1,1,1,1,0,0] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![1,1,0,1,0,-1],![1,0,0,-1,-1,-1],![0,1,-1,-1,0,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff47]; decide
theorem witness48 : Sufficient ![1,11,13,15,25,51] ![1,0,1,0,1,0] := by
  apply certify _ _ [![1,1,1,0,-1,0],![1,-1,0,-1,1,0],![0,1,0,1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff48]; decide
theorem witness49 : Sufficient ![1,13,23,25,33,57] ![1,0,1,0,0,1] := by
  apply certify _ _ [![1,0,1,0,1,-1],![1,0,0,-1,-1,1],![0,1,0,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff49]; decide
theorem witness50 : Sufficient ![1,25,35,45,57,59] ![1,0,1,0,0,1] := by
  apply certify _ _ [![1,-1,-1,0,0,1],![1,1,0,1,1,0],![1,-1,0,-1,0,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff50]; decide
theorem witness51 : Sufficient ![1,11,13,27,37,53] ![1,0,0,1,1,0] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![0,1,0,1,1,1],![0,1,0,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff51]; decide
theorem witness52 : Sufficient ![1,11,13,27,53,63] ![1,0,1,0,0,1] := by
  apply certify _ _ [![1,1,0,0,1,1],![1,-1,0,0,-1,1],![1,0,-1,0,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff52]; decide
theorem witness53 : Sufficient ![1,11,13,37,49,53] ![1,0,1,1,0,0] := by
  apply certify _ _ [![1,1,0,1,-1,0],![1,0,-1,-1,1,0],![0,1,0,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff53]; decide
theorem witness54 : Sufficient ![1,11,21,23,31,55] ![1,1,0,0,1,0] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![1,0,0,1,1,-1],![0,1,1,1,0,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff54]; decide
theorem witness55 : Sufficient ![1,11,21,23,41,43] ![1,0,1,0,0,1] := by
  apply certify _ _ [![1,0,-1,-1,0,1],![0,0,1,1,1,1],![0,0,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff55]; decide
theorem witness56 : Sufficient ![1,11,21,23,41,63] ![1,0,1,0,0,1] := by
  apply certify _ _ [![1,0,1,0,1,-1],![1,0,0,1,1,1],![1,0,0,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff56]; decide
theorem witness57 : Sufficient ![1,11,23,41,43,63] ![1,0,0,0,1,1] := by
  apply certify _ _ [![1,0,1,1,0,1],![1,0,-1,-1,0,1],![1,0,-1,0,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff57]; decide
theorem witness58 : Sufficient ![1,11,21,23,31,55] ![1,1,1,0,0,0] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![1,0,0,1,1,-1],![0,1,1,1,0,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff58]; decide
theorem witness59 : Sufficient ![1,11,21,23,31,55] ![1,0,1,0,1,0] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![1,0,0,1,1,-1],![0,1,1,1,0,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff59]; decide
theorem witness60 : Sufficient ![1,21,31,33,41,55] ![1,1,0,1,0,0] := by
  apply certify _ _ [![1,1,0,1,0,-1],![1,0,1,0,1,1],![1,0,0,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff60]; decide
theorem witness61 : Sufficient ![1,21,31,33,41,55] ![1,1,1,0,0,0] := by
  apply certify _ _ [![1,1,0,1,0,-1],![1,0,1,0,1,1],![1,0,0,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff61]; decide
theorem witness62 : Sufficient ![1,31,41,43,55,63] ![1,1,0,1,0,0] := by
  apply certify _ _ [![1,1,1,0,1,0],![1,-1,0,-1,-1,0],![0,1,-1,0,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff62]; decide
theorem witness63 : Sufficient ![1,11,23,31,33,55] ![1,1,0,0,1,0] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![1,0,1,1,0,-1],![1,0,-1,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff63]; decide
theorem witness64 : Sufficient ![1,13,15,25,27,63] ![1,1,0,0,0,1] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![0,1,-1,-1,1,0],![0,1,0,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff64]; decide
theorem witness65 : Sufficient ![1,13,15,25,27,63] ![1,0,0,1,0,1] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![0,1,-1,-1,1,0],![0,1,0,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff65]; decide
theorem witness66 : Sufficient ![1,13,15,29,31,55] ![1,0,1,1,0,0] := by
  apply certify _ _ [![1,1,1,-1,0,0],![0,1,-1,-1,1,0],![0,1,0,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff66]; decide
theorem witness67 : Sufficient ![1,13,41,43,45,59] ![1,1,0,1,0,0] := by
  apply certify _ _ [![1,1,0,0,1,-1],![1,0,-1,-1,-1,0],![1,-1,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff67]; decide
theorem witness68 : Sufficient ![1,13,27,55,57,59] ![1,1,0,0,1,0] := by
  apply certify _ _ [![1,1,0,1,0,1],![1,-1,0,0,-1,-1],![0,1,-1,-1,0,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff68]; decide
theorem witness69 : Sufficient ![1,15,17,19,35,39] ![1,0,1,1,0,0] := by
  apply certify _ _ [![1,1,0,1,-1,0],![1,0,-1,-1,1,0],![0,1,0,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff69]; decide
theorem witness70 : Sufficient ![17,21,35,39,53,55] ![1,0,1,0,0,1] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,1,0,0,1],![0,1,-1,-1,1,0]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff70]; decide
theorem witness71 : Sufficient ![1,19,21,23,39,45] ![1,0,1,0,0,1] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![1,0,1,1,0,-1],![0,0,1,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff71]; decide
theorem witness72 : Sufficient ![1,19,21,23,25,63] ![0,1,0,1,0,1] := by
  apply certify _ _ [![0,1,-1,-1,1,0],![0,1,1,1,0,-1],![0,1,1,0,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff72]; decide
theorem witness73 : Sufficient ![1,19,21,23,25,63] ![0,0,1,1,0,1] := by
  apply certify _ _ [![0,1,-1,-1,1,0],![0,1,1,1,0,-1],![0,1,1,0,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff73]; decide
theorem witness74 : Sufficient ![1,21,23,31,41,43] ![1,1,0,0,0,1] := by
  apply certify _ _ [![1,-1,-1,0,0,1],![0,1,1,0,1,1],![0,1,-1,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff74]; decide
theorem witness75 : Sufficient ![1,27,29,31,33,37] ![0,0,1,1,1,0] := by
  apply certify _ _ [![0,1,-1,-1,1,0],![0,1,0,1,1,1],![0,1,0,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff75]; decide
theorem witness76 : Sufficient ![3,17,21,35,37,57] ![0,1,0,1,1,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,0,0,1,-1],![1,1,-1,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff76]; decide
theorem witness77 : Sufficient ![1,3,19,21,39,63] ![1,0,1,1,0,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,0,-1,-1,1,0],![0,1,0,1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff77]; decide
theorem witness78 : Sufficient ![3,19,21,41,45,61] ![0,1,0,1,1,0] := by
  apply certify _ _ [![1,1,0,0,1,1],![1,-1,0,0,-1,1],![0,1,0,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff78]; decide
theorem witness79 : Sufficient ![3,19,23,41,43,61] ![0,0,1,1,1,0] := by
  apply certify _ _ [![1,0,1,1,0,1],![1,0,-1,-1,0,1],![0,0,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff79]; decide
theorem witness80 : Sufficient ![3,19,23,43,45,61] ![0,1,1,0,1,0] := by
  apply certify _ _ [![1,1,1,0,-1,0],![1,1,0,0,1,1],![1,-1,0,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff80]; decide
theorem witness81 : Sufficient ![1,3,21,25,41,61] ![1,0,1,0,1,0] := by
  apply certify _ _ [![1,1,1,-1,0,0],![1,0,-1,0,-1,1],![1,0,0,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff81]; decide
theorem witness82 : Sufficient ![3,23,25,29,53,55] ![0,1,1,0,1,0] := by
  apply certify _ _ [![1,1,0,1,0,-1],![1,-1,0,0,-1,-1],![0,1,-1,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff82]; decide
theorem witness83 : Sufficient ![3,23,25,47,49,55] ![0,1,1,0,1,0] := by
  apply certify _ _ [![1,1,0,1,0,1],![0,1,-1,-1,1,0],![0,1,0,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff83]; decide
theorem witness84 : Sufficient ![1,3,27,29,35,59] ![1,1,0,0,1,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![0,1,1,1,0,-1],![0,1,-1,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff84]; decide
theorem witness85 : Sufficient ![1,27,29,31,35,37] ![0,0,1,1,1,0] := by
  apply certify _ _ [![0,1,1,0,1,1],![0,1,-1,0,-1,1],![0,0,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff85]; decide
theorem witness86 : Sufficient ![1,27,29,33,35,37] ![0,0,1,1,1,0] := by
  apply certify _ _ [![0,1,-1,-1,1,0],![0,1,1,0,1,1],![0,1,-1,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff86]; decide
theorem witness87 : Sufficient ![1,27,31,33,35,37] ![0,0,1,1,1,0] := by
  apply certify _ _ [![0,1,1,1,0,1],![0,1,-1,-1,0,1],![0,0,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff87]; decide
theorem witness88 : Sufficient ![1,3,27,29,35,59] ![1,1,0,1,0,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![0,1,1,1,0,-1],![0,1,-1,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff88]; decide
theorem witness89 : Sufficient ![1,3,27,29,35,59] ![1,0,0,1,1,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![0,1,1,1,0,-1],![0,1,-1,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff89]; decide
theorem witness90 : Sufficient ![1,3,27,29,37,59] ![1,1,0,1,0,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![0,1,1,1,0,-1],![0,1,0,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff90]; decide
theorem witness91 : Sufficient ![1,3,27,31,37,59] ![1,1,0,1,0,0] := by
  apply certify _ _ [![1,1,1,-1,0,0],![1,0,1,1,0,-1],![1,0,0,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff91]; decide
theorem witness92 : Sufficient ![1,3,29,35,37,59] ![1,1,0,1,0,0] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![0,1,1,0,1,1],![0,1,0,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff92]; decide
theorem witness93 : Sufficient ![1,3,29,35,37,59] ![1,1,1,0,0,0] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![0,1,1,0,1,1],![0,1,0,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff93]; decide
theorem witness94 : Sufficient ![1,3,29,35,37,59] ![1,0,1,1,0,0] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![0,1,1,0,1,1],![0,1,0,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff94]; decide
theorem witness95 : Sufficient ![1,3,5,27,29,37] ![1,1,0,0,1,0] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![0,1,-1,-1,1,0],![0,1,1,0,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff95]; decide
theorem witness96 : Sufficient ![1,3,5,27,29,61] ![1,1,0,0,1,0] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![0,1,-1,-1,1,0],![0,0,1,1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff96]; decide
theorem witness97 : Sufficient ![1,3,5,27,59,63] ![1,1,0,0,0,1] := by
  apply certify _ _ [![1,1,0,0,1,-1],![1,0,1,0,1,1],![1,0,-1,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff97]; decide
theorem witness98 : Sufficient ![1,3,5,27,29,61] ![1,1,0,0,0,1] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![0,1,-1,-1,1,0],![0,0,1,1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff98]; decide
theorem witness99 : Sufficient ![1,3,5,27,29,61] ![1,0,0,0,1,1] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![0,1,-1,-1,1,0],![0,0,1,1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff99]; decide
theorem witness100 : Sufficient ![1,3,5,27,31,37] ![1,1,0,0,1,0] := by
  apply certify _ _ [![1,1,0,1,-1,0],![1,0,-1,-1,1,0],![1,0,1,0,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff100]; decide
theorem witness101 : Sufficient ![1,3,5,27,59,61] ![1,1,0,0,0,1] := by
  apply certify _ _ [![1,-1,0,0,-1,1],![0,1,1,0,1,1],![0,1,-1,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff101]; decide
theorem witness102 : Sufficient ![1,3,5,29,35,59] ![1,0,0,1,1,0] := by
  apply certify _ _ [![1,0,1,1,-1,0],![0,0,1,1,1,1],![0,0,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff102]; decide
theorem witness103 : Sufficient ![1,3,5,35,37,61] ![1,1,0,1,0,0] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![0,1,-1,-1,1,0],![0,0,1,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff103]; decide
theorem witness104 : Sufficient ![1,3,5,35,37,61] ![1,1,0,0,0,1] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![0,1,-1,-1,1,0],![0,0,1,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff104]; decide
theorem witness105 : Sufficient ![1,3,5,35,37,61] ![1,0,0,1,0,1] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![0,1,-1,-1,1,0],![0,0,1,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff105]; decide
theorem witness106 : Sufficient ![1,3,5,29,59,61] ![1,1,0,0,0,1] := by
  apply certify _ _ [![1,-1,0,0,-1,1],![0,1,1,0,1,1],![0,1,-1,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff101]; decide
theorem witness107 : Sufficient ![1,3,5,31,59,61] ![1,1,0,0,0,1] := by
  apply certify _ _ [![1,-1,0,0,-1,1],![0,1,1,0,1,1],![0,1,-1,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff101]; decide
theorem witness108 : Sufficient ![1,3,5,35,37,45] ![1,1,0,0,0,1] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![0,1,-1,-1,1,0],![0,1,1,0,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff106]; decide
theorem witness109 : Sufficient ![1,3,5,37,47,49] ![1,1,0,0,1,0] := by
  apply certify _ _ [![1,-1,0,0,-1,1],![0,1,-1,0,-1,1],![0,0,1,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff107]; decide
theorem witness110 : Sufficient ![1,3,5,7,11,53] ![1,0,1,1,0,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,0,1,-1,0],![1,0,-1,-1,1,0]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff30]; decide
theorem witness111 : Sufficient ![1,3,5,7,11,53] ![1,1,1,0,0,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,0,1,-1,0],![1,0,-1,-1,1,0]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff108]; decide
theorem witness112 : Sufficient ![1,3,11,53,57,59] ![1,0,0,0,1,1] := by
  apply certify _ _ [![1,1,0,1,-1,0],![1,-1,0,0,-1,1],![1,0,1,0,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff109]; decide
theorem witness113 : Sufficient ![1,3,5,7,39,49] ![1,1,0,0,1,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![0,1,0,1,1,-1],![1,-1,1,1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff110]; decide
theorem witness114 : Sufficient ![1,9,11,13,17,19] ![1,1,1,0,0,0] := by
  apply certify _ _ [![1,-1,-1,0,0,1],![0,1,-1,0,-1,1],![0,0,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff111]; decide
theorem witness115 : Sufficient ![1,5,9,11,13,23] ![1,1,1,0,0,0] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![1,0,1,0,1,-1],![1,0,0,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff112]; decide
theorem witness116 : Sufficient ![1,9,13,15,19,21] ![1,1,1,0,0,0] := by
  apply certify _ _ [![1,-1,-1,0,0,1],![0,1,-1,-1,1,0],![0,0,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff113]; decide
theorem witness117 : Sufficient ![1,3,5,53,55,63] ![1,1,0,0,0,1] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![0,1,-1,-1,1,0],![0,1,1,0,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff106]; decide
theorem witness118 : Sufficient ![1,5,9,55,57,59] ![1,1,0,0,0,1] := by
  apply certify _ _ [![1,-1,0,-1,0,1],![0,1,1,1,0,1],![0,1,-1,-1,0,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff114]; decide
theorem witness119 : Sufficient ![5,7,9,55,57,63] ![1,1,0,0,1,0] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![0,1,1,1,1,0],![0,1,-1,-1,1,0]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff115]; decide
theorem witness120 : Sufficient ![1,7,9,55,57,59] ![0,1,0,0,1,1] := by
  apply certify _ _ [![0,1,1,1,1,0],![0,1,-1,-1,1,0],![0,1,-1,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff116]; decide
theorem witness121 : Sufficient ![1,3,5,9,11,55] ![1,1,1,0,0,0] := by
  apply certify _ _ [![1,1,1,-1,0,0],![1,-1,0,-1,1,0],![0,1,-1,-1,1,0]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff117]; decide
theorem witness122 : Sufficient ![1,5,27,29,31,61] ![1,0,0,1,0,1] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![1,0,0,1,1,-1],![0,1,1,1,0,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff118]; decide
theorem witness123 : Sufficient ![1,5,27,29,31,59] ![1,0,0,1,1,0] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![1,0,1,0,1,-1],![1,0,0,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff35]; decide
theorem witness124 : Sufficient ![1,5,29,31,37,59] ![1,0,1,1,0,0] := by
  apply certify _ _ [![1,1,0,1,-1,0],![1,0,-1,-1,0,1],![1,0,0,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff119]; decide
theorem witness125 : Sufficient ![1,7,9,17,33,59] ![1,0,1,1,0,0] := by
  apply certify _ _ [![1,1,1,-1,0,0],![0,1,1,1,-1,0],![0,0,1,1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff120]; decide
theorem witness126 : Sufficient ![1,9,19,21,31,59] ![1,1,0,0,0,1] := by
  apply certify _ _ [![1,1,0,1,-1,0],![0,1,-1,-1,1,0],![0,1,1,0,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff121]; decide
theorem witness127 : Sufficient ![1,9,11,21,39,51] ![1,0,1,0,1,0] := by
  apply certify _ _ [![1,1,1,-1,0,0],![1,0,1,0,1,-1],![0,1,0,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff122]; decide
theorem witness128 : Sufficient ![1,9,11,31,41,49] ![1,1,0,0,0,1] := by
  apply certify _ _ [![1,1,0,1,-1,0],![1,-1,0,0,-1,1],![1,0,-1,-1,1,0]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff123]; decide
theorem witness129 : Sufficient ![1,9,11,21,23,53] ![1,0,1,1,0,0] := by
  apply certify _ _ [![1,1,1,-1,0,0],![0,1,-1,-1,1,0],![0,1,0,1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff124]; decide
theorem witness130 : Sufficient ![1,9,11,23,31,41] ![1,0,1,0,1,0] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![1,1,0,0,1,-1],![1,0,-1,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff125]; decide
theorem witness131 : Sufficient ![1,9,11,21,23,53] ![1,0,1,0,0,1] := by
  apply certify _ _ [![1,1,1,-1,0,0],![0,1,-1,-1,1,0],![0,1,0,1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff126]; decide
theorem witness132 : Sufficient ![1,9,11,21,23,53] ![1,0,0,1,0,1] := by
  apply certify _ _ [![1,1,1,-1,0,0],![0,1,-1,-1,1,0],![0,1,0,1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff127]; decide
theorem witness133 : Sufficient ![1,9,11,21,23,55] ![1,0,1,1,0,0] := by
  apply certify _ _ [![1,1,1,-1,0,0],![0,1,-1,-1,1,0],![0,0,1,1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff128]; decide
theorem witness134 : Sufficient ![1,9,11,21,41,55] ![1,0,1,1,0,0] := by
  apply certify _ _ [![1,1,1,-1,0,0],![0,1,1,1,-1,0],![0,0,1,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff129]; decide
theorem witness135 : Sufficient ![1,9,11,31,41,63] ![1,0,1,1,0,0] := by
  apply certify _ _ [![1,1,0,1,-1,0],![1,0,-1,-1,1,0],![0,1,0,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff69]; decide
theorem witness136 : Sufficient ![1,9,11,31,41,63] ![1,0,1,0,0,1] := by
  apply certify _ _ [![1,1,0,1,-1,0],![1,0,-1,-1,1,0],![0,1,0,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff130]; decide
theorem witness137 : Sufficient ![1,9,21,31,33,41] ![1,0,1,0,1,0] := by
  apply certify _ _ [![1,1,1,-1,0,0],![1,1,0,1,0,-1],![1,-1,0,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff131]; decide
theorem witness138 : Sufficient ![1,9,11,31,33,55] ![0,0,1,1,1,0] := by
  apply certify _ _ [![0,1,-1,-1,1,0],![0,1,0,1,1,1],![0,1,0,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff75]; decide
theorem witness139 : Sufficient ![1,9,11,31,53,55] ![0,0,1,1,1,0] := by
  apply certify _ _ [![0,1,1,0,1,1],![0,1,-1,0,-1,1],![0,0,1,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff132]; decide
theorem witness140 : Sufficient ![1,9,11,33,53,55] ![0,0,1,1,1,0] := by
  apply certify _ _ [![0,1,1,1,-1,0],![0,1,1,0,1,1],![0,1,-1,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff133]; decide
theorem witness141 : Sufficient ![1,9,31,33,53,55] ![0,0,1,1,1,0] := by
  apply certify _ _ [![0,1,1,1,0,1],![0,1,-1,-1,0,1],![0,0,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff87]; decide
theorem witness142 : Sufficient ![1,9,11,23,31,63] ![1,0,1,0,1,0] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![0,1,0,1,1,-1],![0,0,1,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff134]; decide
theorem witness143 : Sufficient ![1,9,17,19,29,45] ![1,1,0,1,0,0] := by
  apply certify _ _ [![1,1,0,1,-1,0],![1,0,-1,0,-1,1],![0,1,1,1,0,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff135]; decide
theorem witness144 : Sufficient ![1,9,17,19,45,47] ![0,1,0,1,1,0] := by
  apply certify _ _ [![0,1,1,1,-1,0],![0,0,1,1,1,1],![0,0,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff136]; decide
theorem witness145 : Sufficient ![1,9,17,19,47,63] ![1,0,0,1,0,1] := by
  apply certify _ _ [![1,0,1,0,1,1],![1,0,-1,0,-1,1],![1,0,0,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff137]; decide
theorem witness146 : Sufficient ![1,17,45,47,55,63] ![1,0,1,0,0,1] := by
  apply certify _ _ [![1,1,1,0,0,-1],![1,1,0,1,0,1],![1,-1,0,-1,0,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff138]; decide
theorem witness147 : Sufficient ![1,9,19,27,29,35] ![1,1,1,0,0,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,1,0,-1,0],![1,-1,0,-1,0,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff139]; decide
theorem witness148 : Sufficient ![1,9,19,29,37,45] ![1,0,0,0,1,1] := by
  apply certify _ _ [![1,1,1,-1,0,0],![1,-1,0,-1,1,0],![1,-1,0,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff140]; decide
theorem witness149 : Sufficient ![1,9,19,27,29,35] ![1,0,1,1,0,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,1,0,-1,0],![1,-1,0,-1,0,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff141]; decide
theorem witness150 : Sufficient ![1,9,21,23,33,53] ![1,0,1,0,0,1] := by
  apply certify _ _ [![1,1,0,1,-1,0],![1,0,-1,0,-1,1],![0,1,1,1,0,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff142]; decide
theorem witness151 : Sufficient ![1,9,21,23,31,55] ![1,0,1,0,1,0] := by
  apply certify _ _ [![1,1,1,0,-1,0],![1,-1,0,-1,1,0],![1,0,0,1,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff143]; decide
theorem witness152 : Sufficient ![1,11,21,23,53,55] ![1,1,0,0,1,0] := by
  apply certify _ _ [![1,0,-1,0,-1,-1],![0,1,1,1,0,-1],![0,0,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff144]; decide
theorem witness153 : Sufficient ![1,27,29,35,59,61] ![1,0,0,1,0,1] := by
  apply certify _ _ [![1,-1,0,-1,0,1],![0,1,-1,0,-1,1],![0,1,0,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff145]; decide
theorem witness154 : Sufficient ![1,5,27,29,31,61] ![1,0,0,1,1,0] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![1,0,0,1,1,-1],![0,1,1,1,0,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff146]; decide
theorem witness155 : Sufficient ![1,5,27,29,31,61] ![1,0,0,0,1,1] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![1,0,0,1,1,-1],![0,1,1,1,0,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff147]; decide
theorem witness156 : Sufficient ![1,3,5,27,33,37] ![1,1,0,0,1,0] := by
  apply certify _ _ [![1,1,0,0,1,-1],![1,0,1,1,-1,0],![1,0,-1,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff148]; decide
theorem witness157 : Sufficient ![1,3,5,29,59,63] ![1,1,0,0,0,1] := by
  apply certify _ _ [![1,1,0,0,1,-1],![1,0,1,0,1,1],![1,0,-1,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff97]; decide
theorem witness158 : Sufficient ![1,9,21,23,33,53] ![1,0,1,0,1,0] := by
  apply certify _ _ [![1,1,0,1,-1,0],![1,0,-1,0,-1,1],![0,1,1,1,0,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff149]; decide
theorem witness159 : Sufficient ![1,9,21,23,33,53] ![1,0,0,0,1,1] := by
  apply certify _ _ [![1,1,0,1,-1,0],![1,0,-1,0,-1,1],![0,1,1,1,0,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff150]; decide
theorem witness160 : Sufficient ![1,9,21,31,33,41] ![1,0,1,1,0,0] := by
  apply certify _ _ [![1,1,1,-1,0,0],![1,1,0,1,0,-1],![1,-1,0,0,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff151]; decide
theorem witness161 : Sufficient ![1,9,11,23,31,63] ![1,0,1,0,0,1] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![0,1,0,1,1,-1],![0,0,1,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff152]; decide
theorem witness162 : Sufficient ![1,9,23,31,33,43] ![1,0,0,0,1,1] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,1,0,-1,0],![1,1,0,0,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff153]; decide
theorem witness163 : Sufficient ![1,5,27,31,35,59] ![1,0,0,1,1,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,-1,0,-1,1,0],![1,0,1,1,0,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff154]; decide
theorem witness164 : Sufficient ![1,5,27,29,31,61] ![0,0,0,1,1,1] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![1,0,0,1,1,-1],![0,1,1,1,0,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff155]; decide
theorem witness165 : Sufficient ![1,5,27,29,31,63] ![0,0,0,1,1,1] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![0,1,1,0,1,-1],![0,1,0,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff156]; decide
theorem witness166 : Sufficient ![1,5,33,35,37,61] ![0,0,1,1,0,1] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![1,0,-1,-1,0,-1],![0,1,0,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff157]; decide
theorem witness167 : Sufficient ![1,5,33,35,37,63] ![0,0,1,1,0,1] := by
  apply certify _ _ [![1,-1,-1,0,1,0],![0,1,-1,-1,0,1],![0,1,-1,0,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff158]; decide
theorem witness168 : Sufficient ![3,5,27,29,33,59] ![1,0,0,1,1,0] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,0,1,1,0,-1],![1,0,0,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff159]; decide
theorem witness169 : Sufficient ![3,5,27,29,35,63] ![1,0,0,0,1,1] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,1,0,-1,0],![1,0,1,0,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff160]; decide
theorem witness170 : Sufficient ![1,5,27,31,33,61] ![0,0,0,1,1,1] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,1,0,-1,0],![1,0,1,0,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff161]; decide
theorem witness171 : Sufficient ![1,9,23,31,33,43] ![1,0,0,1,0,1] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,1,0,-1,0],![1,1,0,0,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff162]; decide
theorem witness172 : Sufficient ![1,9,11,23,31,63] ![0,0,1,0,1,1] := by
  apply certify _ _ [![1,-1,0,-1,1,0],![0,1,0,1,1,-1],![0,0,1,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff163]; decide
theorem witness173 : Sufficient ![1,9,11,23,33,63] ![0,0,1,0,1,1] := by
  apply certify _ _ [![1,1,0,1,-1,0],![1,0,-1,-1,1,0],![0,1,0,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff164]; decide
theorem witness174 : Sufficient ![9,11,21,23,55,63] ![0,1,1,0,0,1] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![0,1,1,1,-1,0],![0,1,-1,0,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff165]; decide
theorem witness175 : Sufficient ![1,9,21,23,33,53] ![0,0,1,0,1,1] := by
  apply certify _ _ [![1,1,0,1,-1,0],![1,0,-1,0,-1,1],![0,1,1,1,0,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff166]; decide
theorem witness176 : Sufficient ![1,9,21,23,33,63] ![0,0,1,0,1,1] := by
  apply certify _ _ [![1,1,0,1,-1,0],![0,1,1,0,1,-1],![0,1,0,1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff167]; decide
theorem witness177 : Sufficient ![1,21,23,31,55,63] ![0,1,0,1,0,1] := by
  apply certify _ _ [![1,0,1,1,-1,0],![0,1,0,-1,-1,-1],![0,0,1,-1,-1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff168]; decide
theorem witness178 : Sufficient ![1,9,23,31,33,43] ![0,0,0,1,1,1] := by
  apply certify _ _ [![1,-1,-1,1,0,0],![1,1,1,0,-1,0],![1,1,0,0,1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff169]; decide
theorem witness179 : Sufficient ![1,1,1,3,7,39] ![3,1,0,0,0,0] := by
  apply certify _ _ [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![0,1,-1,0,0,0],![1,1,1,-1,0,0]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff170]; decide
theorem witness180 : Sufficient ![5,5,7,39,43,47] ![1,0,0,0,0,0] := by
  apply certify _ _ [![1,-1,0,0,0,0]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff171]; decide
theorem witness181 : Sufficient ![1,7,7,39,41,43] ![0,1,0,0,0,0] := by
  apply certify _ _ [![0,1,-1,0,0,0]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff172]; decide
theorem witness182 : Sufficient ![1,7,39,41,43,43] ![2,0,0,0,1,0] := by
  apply certify _ _ [![0,0,0,0,1,-1],![1,0,0,1,1,1],![1,-1,-1,-1,1,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff173]; decide
theorem witness183 : Sufficient ![1,5,7,43,47,47] ![2,0,0,0,1,0] := by
  apply certify _ _ [![0,0,0,0,1,-1],![1,-1,0,-1,1,0],![1,-1,0,-1,0,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff174]; decide
theorem witness184 : Sufficient ![3,5,7,41,41,47] ![1,0,0,1,0,0] := by
  apply certify _ _ [![0,0,0,1,-1,0],![1,1,-1,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff175]; decide
theorem witness185 : Sufficient ![3,5,7,39,45,45] ![1,0,0,0,1,0] := by
  apply certify _ _ [![0,0,0,0,1,-1],![1,1,-1,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff176]; decide
theorem witness186 : Sufficient ![7,39,39,41,43,47] ![0,1,0,0,1,0] := by
  apply certify _ _ [![0,1,-1,0,0,0],![1,1,1,0,1,0]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff177]; decide
theorem witness187 : Sufficient ![3,5,7,39,45,45] ![0,0,0,1,1,0] := by
  apply certify _ _ [![0,0,0,0,1,-1],![1,1,-1,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff178]; decide
theorem witness188 : Sufficient ![5,39,43,45,47,47] ![0,1,0,0,1,0] := by
  apply certify _ _ [![0,0,0,0,1,-1],![1,-1,0,0,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff179]; decide
theorem witness189 : Sufficient ![3,5,7,41,41,47] ![0,0,0,1,0,1] := by
  apply certify _ _ [![0,0,0,1,-1,0],![1,1,-1,-1,-1,-1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff180]; decide
theorem witness190 : Sufficient ![1,5,7,43,47,47] ![1,0,0,1,1,0] := by
  apply certify _ _ [![0,0,0,0,1,-1],![1,-1,0,-1,1,0],![1,-1,0,-1,0,1]]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [highCoeff181]; decide
#print axioms witness190
