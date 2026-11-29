module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a7d4590c8b82; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Balaji2015NodeQueryHereditary.IsRelevantGraph
--   OpenMath.Balaji2015NodeQueryHereditary.propP
--   OpenMath.Balaji2015NodeQueryHereditary.nodeQueryCost
--   OpenMath.Balaji2015NodeQueryHereditary.IsHereditary

theorem OpenMath.Balaji2015NodeQueryHereditary.main_theorem_log_sq :
    ∀ (n : ℕ),
      481 ≤ n →
        ∃ G,
          OpenMath.Balaji2015NodeQueryHereditary.IsRelevantGraph (fun {V} => OpenMath.Balaji2015NodeQueryHereditary.propP)
              G ∧
            9 *
                OpenMath.Balaji2015NodeQueryHereditary.nodeQueryCost
                  (fun {V} => OpenMath.Balaji2015NodeQueryHereditary.propP) G ≤
              821 * Nat.log 2 n ^ 2 := by
  sorry

theorem OpenMath.Balaji2015NodeQueryHereditary.refutation_question1 :
    (OpenMath.Balaji2015NodeQueryHereditary.IsHereditary
        fun {V} => OpenMath.Balaji2015NodeQueryHereditary.propP) ∧
      ∀ (K C N₀ : ℕ),
        1 ≤ K →
          1 ≤ C →
            ∃ n ≥ N₀,
              ∃ G,
                OpenMath.Balaji2015NodeQueryHereditary.IsRelevantGraph
                    (fun {V} => OpenMath.Balaji2015NodeQueryHereditary.propP) G ∧
                  C *
                      OpenMath.Balaji2015NodeQueryHereditary.nodeQueryCost
                          (fun {V} => OpenMath.Balaji2015NodeQueryHereditary.propP) G ^
                        K <
                    n := by
  sorry

end