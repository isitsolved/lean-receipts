module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 13a27b1a8bea; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   CommunicationKrwStrictSupportTreeR1.probDt
--   CommunicationKrwStrictSupportTreeR1.FuncEquiv
--   CommunicationKrwStrictSupportTreeR1.bracketDepth
--   CommunicationKrwStrictSupportTreeR1.strictSupportTree
--   CommunicationKrwStrictSupportTreeR1.ConjectureStatement

theorem CommunicationKrwStrictSupportTreeR1.remark4_arbitrary_small_prob :
    ∀ {ε : ℝ},
      0 < ε →
        ∃ G t,
          ∃ (ht : 1 ≤ t),
            G.depth ≤ 2 ∧
              G.supp = Finset.univ ∧
                t = 2 ^ 5 * Nat.clog 2 (G.leafCount + 2) ∧
                  (CommunicationKrwStrictSupportTreeR1.probDt t ht G fun g =>
                      CommunicationKrwStrictSupportTreeR1.FuncEquiv g G ∧
                        CommunicationKrwStrictSupportTreeR1.bracketDepth
                            (CommunicationKrwStrictSupportTreeR1.strictSupportTree g) ≤
                          2) <
                    ε := by
  sorry

theorem CommunicationKrwStrictSupportTreeR1.not_conjecture_communication_krw_strict_support_tree_r1 :
    ¬CommunicationKrwStrictSupportTreeR1.ConjectureStatement := by
  sorry

end