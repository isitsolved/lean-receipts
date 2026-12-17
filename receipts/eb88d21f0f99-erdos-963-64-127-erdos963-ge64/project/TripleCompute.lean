import TripleLift
namespace H17Proof
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem triplesFirst1 : checkTriples 32 8 [1] (afterClass 1) = true := by
  decide +kernel

theorem triplesFirst2 : checkTriples 32 8 [2] (afterClass 2) = true := by
  decide +kernel

theorem triplesFirst3 : checkTriples 32 8 [3] (afterClass 3) = true := by
  decide +kernel

theorem triplesFirst4 : checkTriples 32 8 [4] (afterClass 4) = true := by
  decide +kernel

theorem triplesFirst5 : checkTriples 32 8 [5] (afterClass 5) = true := by
  decide +kernel

theorem triplesFirst6 : checkTriples 32 8 [6] (afterClass 6) = true := by
  decide +kernel

theorem triplesFirst7 : checkTriples 32 8 [7] (afterClass 7) = true := by
  decide +kernel

theorem triplesFirst8 : checkTriples 32 8 [8] (afterClass 8) = true := by
  decide +kernel

theorem triplesFirst9 : checkTriples 32 8 [9] (afterClass 9) = true := by
  decide +kernel

theorem triplesFirst10 : checkTriples 32 8 [10] (afterClass 10) = true := by
  decide +kernel

theorem triplesFirst11 : checkTriples 32 8 [11] (afterClass 11) = true := by
  decide +kernel

theorem triplesFirst12 : checkTriples 32 8 [12] (afterClass 12) = true := by
  decide +kernel

theorem triplesFirst13 : checkTriples 32 8 [13] (afterClass 13) = true := by
  decide +kernel

theorem triplesFirst14 : checkTriples 32 8 [14] (afterClass 14) = true := by
  decide +kernel

theorem triplesFirst15 : checkTriples 32 8 [15] (afterClass 15) = true := by
  decide +kernel

theorem triplesFirst16 : checkTriples 32 8 [16] (afterClass 16) = true := by
  decide +kernel

theorem triplesFirst17 : checkTriples 32 8 [17] (afterClass 17) = true := by
  decide +kernel

theorem triplesFirst18 : checkTriples 32 8 [18] (afterClass 18) = true := by
  decide +kernel

theorem triplesFirst19 : checkTriples 32 8 [19] (afterClass 19) = true := by
  decide +kernel

theorem triplesFirst20 : checkTriples 32 8 [20] (afterClass 20) = true := by
  decide +kernel

theorem triplesFirst21 : checkTriples 32 8 [21] (afterClass 21) = true := by
  decide +kernel

theorem triplesFirst22 : checkTriples 32 8 [22] (afterClass 22) = true := by
  decide +kernel

theorem triplesFirst23 : checkTriples 32 8 [23] (afterClass 23) = true := by
  decide +kernel

theorem triplesFirst24 : checkTriples 32 8 [24] (afterClass 24) = true := by
  decide +kernel

theorem triplesFirst25 : checkTriples 32 8 [25] (afterClass 25) = true := by
  decide +kernel

theorem triplesFirst26 : checkTriples 32 8 [26] (afterClass 26) = true := by
  decide +kernel

theorem triplesFirst27 : checkTriples 32 8 [27] (afterClass 27) = true := by
  decide +kernel

theorem triplesFirst28 : checkTriples 32 8 [28] (afterClass 28) = true := by
  decide +kernel

theorem triplesFirst29 : checkTriples 32 8 [29] (afterClass 29) = true := by
  decide +kernel

theorem triplesFirst30 : checkTriples 32 8 [30] (afterClass 30) = true := by
  decide +kernel

theorem triplesFirst31 : checkTriples 32 8 [31] (afterClass 31) = true := by
  decide +kernel

theorem checkWithMin (i : Class) (hne : i ≠ 0) :
    checkTriples 32 8 [i] (afterClass i) = true := by
  fin_cases i
  · exact (hne rfl).elim
  · exact triplesFirst1
  · exact triplesFirst2
  · exact triplesFirst3
  · exact triplesFirst4
  · exact triplesFirst5
  · exact triplesFirst6
  · exact triplesFirst7
  · exact triplesFirst8
  · exact triplesFirst9
  · exact triplesFirst10
  · exact triplesFirst11
  · exact triplesFirst12
  · exact triplesFirst13
  · exact triplesFirst14
  · exact triplesFirst15
  · exact triplesFirst16
  · exact triplesFirst17
  · exact triplesFirst18
  · exact triplesFirst19
  · exact triplesFirst20
  · exact triplesFirst21
  · exact triplesFirst22
  · exact triplesFirst23
  · exact triplesFirst24
  · exact triplesFirst25
  · exact triplesFirst26
  · exact triplesFirst27
  · exact triplesFirst28
  · exact triplesFirst29
  · exact triplesFirst30
  · exact triplesFirst31
#print axioms checkWithMin
end H17Proof

