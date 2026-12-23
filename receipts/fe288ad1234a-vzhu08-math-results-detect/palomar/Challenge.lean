module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt fe288ad1234a; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ScoreLists.mean
--   ScoreLists.TestList
--   ScoreLists.BadRight
--   ScoreLists.BadLeft

theorem ScoreLists.detect :
    ∀ {I : Type u_1} {S : Type u_2} {L : Type u_3} {R : Type u_4} {n : ℕ} [inst : Fintype I]
      [Nonempty I] (δ : ℝ),
      0 < δ →
        ∀ (X Y : S → I → ℝ) (sX sY : S) (w : I → ℝ),
          2 * δ ≤ ScoreLists.mean w →
            (∀ (i : I), w i - δ ≤ Y sX i - X sX i) →
              (∀ (i : I), w i - δ ≤ Y sY i - X sY i) →
                ∀ (left : L → ScoreLists.TestList I S n) (right : R → ScoreLists.TestList I S n) (win : L → R → Prop)
                  (l : L) (r : R),
                  (left l).s = sX →
                    (right r).s = sY →
                      (left l).a ≤ ScoreLists.mean (X sX) + δ / 8 →
                        (right r).a ≤ 1 - ScoreLists.mean (Y sY) + δ / 8 →
                          (∀ (j : Fin n), X (left l).s ((left l).pos j) < (left l).t j) →
                            (∀ (j : Fin n), (right r).t j ≤ Y (right r).s ((right r).pos j)) →
                              (∀ (r' : R), ScoreLists.BadRight δ X (right r') → win l r') →
                                (∀ (l' : L), ScoreLists.BadLeft δ Y (left l') → ¬win l' r) →
                                  (∃ j, Y sX ((left l).pos j) - X sX ((left l).pos j) > δ / 8) ∨
                                    ∃ j, Y sY ((right r).pos j) - X sY ((right r).pos j) > δ / 8 := by
  sorry

theorem DigitMoments.rank_le_half :
    ∀ {ι : Type u_1} {κ : Type u_2} [Fintype ι] [inst : Fintype κ] [DecidableEq ι]
      [inst_2 : DecidableEq κ] (A : Matrix ι κ ℚ),
      (∀ (j : κ), ∃ u, u j ≠ 0 ∧ A * Matrix.diagonal u * A.transpose = 0) → 2 * A.rank ≤ Fintype.card κ := by
  sorry

end