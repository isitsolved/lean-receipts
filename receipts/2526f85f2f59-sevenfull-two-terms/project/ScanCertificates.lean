import SmallScan
namespace Prizmic.Small
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

private theorem c0 : check ⟨6,14,43,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c1 : check ⟨6,18,55,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c2 : check ⟨6,16,50,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c3 : check ⟨6,20,62,5,6,9,5,1⟩ = true := by decide +kernel
private theorem c4 : check ⟨6,18,57,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c5 : check ⟨6,22,69,5,6,11,5,1⟩ = true := by decide +kernel
private theorem c6 : check ⟨6,18,53,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c7 : check ⟨6,22,65,9,6,7,1,7⟩ = true := by decide +kernel
private theorem c8 : check ⟨6,20,58,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c9 : check ⟨6,24,70,11,6,7,1,7⟩ = true := by decide +kernel
private theorem c10 : check ⟨8,18,73,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c11 : check ⟨8,22,89,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c12 : check ⟨8,26,105,8,8,10,2,6⟩ = true := by decide +kernel
private theorem c13 : check ⟨8,20,82,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c14 : check ⟨8,24,98,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c15 : check ⟨8,28,114,8,8,12,2,6⟩ = true := by decide +kernel
private theorem c16 : check ⟨8,22,91,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c17 : check ⟨8,26,107,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c18 : check ⟨8,30,123,8,8,14,2,6⟩ = true := by decide +kernel
private theorem c19 : check ⟨8,24,100,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c20 : check ⟨8,28,116,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c21 : check ⟨8,32,132,8,8,16,2,6⟩ = true := by decide +kernel
private theorem c22 : check ⟨8,22,87,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c23 : check ⟨8,26,103,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c24 : check ⟨8,30,119,12,8,10,2,6⟩ = true := by decide +kernel
private theorem c25 : check ⟨8,24,94,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c26 : check ⟨8,28,110,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c27 : check ⟨8,32,126,14,8,10,2,6⟩ = true := by decide +kernel
private theorem c28 : check ⟨8,26,101,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c29 : check ⟨8,30,117,0,0,0,0,0⟩ = true := by decide +kernel
private theorem c30 : check ⟨8,34,133,16,8,10,2,6⟩ = true := by decide +kernel

theorem certified {s : Spec} (h : s ∈ table) : check s = true := by
  simp only [table,List.mem_cons,List.not_mem_nil] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · contradiction

end Prizmic.Small

#print axioms Prizmic.Small.certified

