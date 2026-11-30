import TriangleTable

namespace HuberTriangle

private def stepOK (i : ℕ) : Bool :=
  let u := greedyRow i
  let v := greedyRow (i+1)
  decide (Primitive v) && decide (Extends u v) && checkPair u v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem all_steps : (List.range 94).all stepOK = true := by decide +kernel

theorem prefix_step (i : ℕ) (hi : i < 94) : GreedyStep (greedyRow i) (greedyRow (i+1)) := by
  have h := List.all_eq_true.mp all_steps i (List.mem_range.mpr hi)
  obtain ⟨h',hc⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,he⟩ := Bool.and_eq_true_iff.mp h'
  exact check_sound (of_decide_eq_true hp) (of_decide_eq_true he) hc

#print axioms prefix_step
end HuberTriangle
