module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 14a887707950; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Theory.ExpandingHistory.stability

theorem Theory.ExpandingHistory.solution :
    UnsolvedTargets.threeConstantRecovery := by
  sorry

theorem Theory.ExpandingHistory.inverse :
    ∀ {P Q : UnsolvedTargets.ExpandingProbe.Parameters}
      (A : UnsolvedTargets.ExpandingProbe.History P) (B : UnsolvedTargets.ExpandingProbe.History Q) {x y : Fin 3 → ℝ}
      {ε : ℝ},
      UnsolvedTargets.ExpandingProbe.times x →
        UnsolvedTargets.ExpandingProbe.times y →
          UnsolvedTargets.ExpandingProbe.close A B x y ε →
            |P.κ - Q.κ| + |P.Λ - Q.Λ| + |P.k - Q.k| ≤ Theory.ExpandingHistory.stability * ε := by
  sorry

theorem Theory.ExpandingHistory.exact_parameters :
    ∀ {P Q : UnsolvedTargets.ExpandingProbe.Parameters}
      (A : UnsolvedTargets.ExpandingProbe.History P) (B : UnsolvedTargets.ExpandingProbe.History Q) {x y : Fin 3 → ℝ},
      UnsolvedTargets.ExpandingProbe.times x →
        UnsolvedTargets.ExpandingProbe.times y →
          UnsolvedTargets.ExpandingProbe.close A B x y 0 → P.κ = Q.κ ∧ P.Λ = Q.Λ ∧ P.k = Q.k := by
  sorry

end