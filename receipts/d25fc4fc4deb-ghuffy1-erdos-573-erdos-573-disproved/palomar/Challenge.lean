module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d25fc4fc4deb; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos573.cycleExtremalNumber
--   Erdos573.Asymptotic.constructionEdges
--   Erdos573.Asymptotic.constructionOrder

theorem Erdos573.erdos_573_disproved :
    ¬Asymptotics.IsEquivalent Filter.atTop
        (fun n => ↑(Erdos573.cycleExtremalNumber {3, 4} n)) fun n => (↑n / 2) ^ (3 / 2) := by
  sorry

theorem Erdos573.constructed_graph_lower_bound :
    ∀ (h : ℕ),
      Erdos573.Asymptotic.constructionEdges h ≤
        Erdos573.cycleExtremalNumber {3, 4} (Erdos573.Asymptotic.constructionOrder h) := by
  sorry

end