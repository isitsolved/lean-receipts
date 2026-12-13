import CapChordConic101
import CapChordAdd101

namespace CapChordGoal101
open CapChordData101 CapChordDual101 CapChordLabels101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem goal (D J:ℕ) (hd:2≤D) (_hj:0<J) : Goal D J:=by
  obtain ⟨k,n,hk,step⟩:=conics D J hd
  obtain ⟨K,N,finish⟩:=labels D k hd hk
  refine ⟨K,n+N,?_⟩
  intro ι m E X Z P b Y big den recd
  obtain ⟨F,hF,dF,eq⟩:=step (by omega : n≤m) den recd
  obtain ⟨G,hG,dG,w⟩:=finish (by omega : N≤m) dF (recd.sub hF) eq
  exact ⟨G,hG.trans hF,dG,w⟩
end
end CapChordGoal101
#print axioms CapChordGoal101.goal
