import ParityProof.Layer05
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
def start06_0 : List Nat := [24,25,26,27,72,73,74,75,88,91,96,97,98,99,100,103,104,107,108,109,110,111]
def out06_0 : List Nat := [96,97,98,99,100,103,104,107,108,109,110,111,289,291,292,293,294,295,297,299,300,301,302,303,352,353,354,355,364,365,366,367,385,387,388,389,390,391,393,395,396,397,398,399,400,401,402,403,412,413,414,415,417,419,428,429,432,433,434,435,436,437,438,439,440,441,444,445]
theorem check06_0 : extend 6 start06_0 = out06_0 := by decide +kernel
def pool06 : List Nat := out06_0 ++ []
theorem exact06 : layer 2 = pool06 := by
  change extend 6 (layer 1) = _
  rw [exact05]
  have h : pool05 = start06_0 ++ [] := by rfl
  rw [h]
  simp only [extend_append,check06_0,pool06]
  rfl
end ParityPalettes
