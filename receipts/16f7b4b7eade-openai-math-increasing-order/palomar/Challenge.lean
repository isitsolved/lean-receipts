module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 16f7b4b7eade; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem OAI.JointDickmanPaper.increasing_order :
    Filter.Tendsto
      (OAI.JointDickman.realDensity fun n => n.maxPrimeFac < (n + 1).maxPrimeFac) Filter.atTop (nhds (1 / 2)) := by
  sorry

theorem OAI.JointDickmanPaper.decreasing_order :
    Filter.Tendsto
      (OAI.JointDickman.realDensity fun n => (n + 1).maxPrimeFac < n.maxPrimeFac) Filter.atTop (nhds (1 / 2)) := by
  sorry

theorem OAI.JointDickmanPaper.joint_law :
    ∀ (a b : ℝ),
      0 < a →
        a < 1 →
          0 < b →
            b < 1 →
              Filter.Tendsto (OAI.JointDickman.realDensity fun n => ↑n.maxPrimeFac ≤ ↑n ^ a ∧ ↑(n + 1).maxPrimeFac ≤ ↑n ^ b)
                Filter.atTop
                (nhds
                  (OAI.Erdos970.NumberTheoryLean.Dickman.rho (1 / a) * OAI.Erdos970.NumberTheoryLean.Dickman.rho (1 / b))) := by
  sorry

end