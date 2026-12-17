import NineSearch
namespace H17Proof
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem nineFirst1 : checkNine 32 7 [1] (afterClass 1) = true := by
  decide +kernel

theorem nineFirst2 : checkNine 32 7 [2] (afterClass 2) = true := by
  decide +kernel

theorem nineFirst3 : checkNine 32 7 [3] (afterClass 3) = true := by
  decide +kernel

theorem nineFirst4 : checkNine 32 7 [4] (afterClass 4) = true := by
  decide +kernel

theorem nineFirst5 : checkNine 32 7 [5] (afterClass 5) = true := by
  decide +kernel

theorem nineFirst6 : checkNine 32 7 [6] (afterClass 6) = true := by
  decide +kernel

theorem nineFirst7 : checkNine 32 7 [7] (afterClass 7) = true := by
  decide +kernel

theorem nineFirst8 : checkNine 32 7 [8] (afterClass 8) = true := by
  decide +kernel

theorem nineFirst9 : checkNine 32 7 [9] (afterClass 9) = true := by
  decide +kernel

theorem nineFirst10 : checkNine 32 7 [10] (afterClass 10) = true := by
  decide +kernel

theorem nineFirst11 : checkNine 32 7 [11] (afterClass 11) = true := by
  decide +kernel

theorem nineFirst12 : checkNine 32 7 [12] (afterClass 12) = true := by
  decide +kernel

theorem nineFirst13 : checkNine 32 7 [13] (afterClass 13) = true := by
  decide +kernel

theorem nineFirst14 : checkNine 32 7 [14] (afterClass 14) = true := by
  decide +kernel

theorem nineFirst15 : checkNine 32 7 [15] (afterClass 15) = true := by
  decide +kernel

theorem nineFirst16 : checkNine 32 7 [16] (afterClass 16) = true := by
  decide +kernel

theorem nineFirst17 : checkNine 32 7 [17] (afterClass 17) = true := by
  decide +kernel

theorem nineFirst18 : checkNine 32 7 [18] (afterClass 18) = true := by
  decide +kernel

theorem nineFirst19 : checkNine 32 7 [19] (afterClass 19) = true := by
  decide +kernel

theorem nineFirst20 : checkNine 32 7 [20] (afterClass 20) = true := by
  decide +kernel

theorem nineFirst21 : checkNine 32 7 [21] (afterClass 21) = true := by
  decide +kernel

theorem nineFirst22 : checkNine 32 7 [22] (afterClass 22) = true := by
  decide +kernel

theorem nineFirst23 : checkNine 32 7 [23] (afterClass 23) = true := by
  decide +kernel

theorem nineFirst24 : checkNine 32 7 [24] (afterClass 24) = true := by
  decide +kernel

theorem nineFirst25 : checkNine 32 7 [25] (afterClass 25) = true := by
  decide +kernel

theorem nineFirst26 : checkNine 32 7 [26] (afterClass 26) = true := by
  decide +kernel

theorem nineFirst27 : checkNine 32 7 [27] (afterClass 27) = true := by
  decide +kernel

theorem nineFirst28 : checkNine 32 7 [28] (afterClass 28) = true := by
  decide +kernel

theorem nineFirst29 : checkNine 32 7 [29] (afterClass 29) = true := by
  decide +kernel

theorem nineFirst30 : checkNine 32 7 [30] (afterClass 30) = true := by
  decide +kernel

theorem nineFirst31 : checkNine 32 7 [31] (afterClass 31) = true := by
  decide +kernel

theorem checkNineWithMin (i : Class) (hne : i ≠ 0) :
    checkNine 32 7 [i] (afterClass i) = true := by
  fin_cases i
  · exact (hne rfl).elim
  · exact nineFirst1
  · exact nineFirst2
  · exact nineFirst3
  · exact nineFirst4
  · exact nineFirst5
  · exact nineFirst6
  · exact nineFirst7
  · exact nineFirst8
  · exact nineFirst9
  · exact nineFirst10
  · exact nineFirst11
  · exact nineFirst12
  · exact nineFirst13
  · exact nineFirst14
  · exact nineFirst15
  · exact nineFirst16
  · exact nineFirst17
  · exact nineFirst18
  · exact nineFirst19
  · exact nineFirst20
  · exact nineFirst21
  · exact nineFirst22
  · exact nineFirst23
  · exact nineFirst24
  · exact nineFirst25
  · exact nineFirst26
  · exact nineFirst27
  · exact nineFirst28
  · exact nineFirst29
  · exact nineFirst30
  · exact nineFirst31
#print axioms checkNineWithMin
end H17Proof


