module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt e0674e64ca03; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   GallaiPathDecomposition.IsPathDecomp

theorem GallaiPathDecomposition.gallai_regular_path_bound :
    ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V]
      (G : SimpleGraph V) [inst_2 : DecidableRel G.Adj] {d : ℕ},
      4 ≤ d →
        G.IsRegularOfDegree d →
          ∃ parts, GallaiPathDecomposition.IsPathDecomp G parts ∧ 3456 * parts.length ≤ 2303 * Fintype.card V := by
  sorry

theorem GallaiPathDecomposition.gallai_connected_regular_path_bound :
    ∀ {V : Type u_1} [inst : Fintype V]
      [inst_1 : DecidableEq V] (G : SimpleGraph V) [inst_2 : DecidableRel G.Adj] {d : ℕ},
      G.Connected →
        4 ≤ Fintype.card V →
          G.IsRegularOfDegree d →
            ∃ parts, GallaiPathDecomposition.IsPathDecomp G parts ∧ 3456 * parts.length ≤ 2303 * Fintype.card V := by
  sorry

theorem GallaiPathDecomposition.gallai_connected_bounded_ratio_path_bound :
    ∀ {V : Type u_1} [inst : Fintype V]
      [inst_1 : DecidableEq V] (G : SimpleGraph V) [inst_2 : DecidableRel G.Adj] {ratio : ℚ},
      1 ≤ ratio →
        G.Connected →
          4 ≤ Fintype.card V →
            ↑G.maxDegree * ↑(Fintype.card V) ≤ ratio * (2 * ↑G.edgeFinset.card) →
              ∃ parts,
                GallaiPathDecomposition.IsPathDecomp G parts ∧
                  ↑parts.length ≤ (2 / 3 - 1 / (120000 * ratio ^ 2)) * ↑(Fintype.card V) + 1 := by
  sorry

end