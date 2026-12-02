import ParityProof.Layer04
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
def start05_0 : List Nat := [6,18,22,24,25,26,27]
def out05_0 : List Nat := [24,25,26,27,72,73,74,75,88,91,96,97,98,99,100,103,104,107,108,109,110,111]
theorem check05_0 : extend 5 start05_0 = out05_0 := by decide +kernel
def pool05 : List Nat := out05_0 ++ []
theorem exact05 : layer 1 = pool05 := by
  change extend 5 (layer 0) = _
  rw [exact04]
  have h : pool04 = start05_0 ++ [] := by rfl
  rw [h]
  simp only [extend_append,check05_0,pool05]
  rfl
end ParityPalettes
