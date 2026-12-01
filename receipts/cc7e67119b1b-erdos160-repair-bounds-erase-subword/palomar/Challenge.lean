module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt cc7e67119b1b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   PuncturedColourings.erase
--   PuncturedColourings.follows
--   PuncturedColourings.valid
--   PuncturedColourings.move
--   PuncturedColourings.atPos
--   PuncturedColourings.holeList
--   PuncturedColourings.equalPairs
--   PuncturedColourings.total
--   PuncturedColourings.fullColour
--   PuncturedColourings.inClass
--   PuncturedColourings.pairShade

theorem PuncturedColourings.erase_subword :
    ∀ {ι : Type u_1} {C : Type u_2} [inst : DecidableEq ι] [DecidableEq C]
      {w : ι → Option C} {p i : ι} {c : C}, PuncturedColourings.erase p w i = some c → w i = some c := by
  sorry

theorem PuncturedColourings.followsErase :
    ∀ {ι : Type u_1} {C : Type u_2} [inst : DecidableEq ι] [inst_1 : DecidableEq C]
      {S : Finset C} {u w : ι → Option C},
      PuncturedColourings.follows S u w → ∀ (p : ι), PuncturedColourings.follows S u (PuncturedColourings.erase p w) := by
  sorry

theorem PuncturedColourings.validErase :
    ∀ {ι : Type u_1} {C : Type u_2} [inst : DecidableEq ι] [DecidableEq C]
      {rows : Set (Fin 4 → ι)} {good : (Fin 4 → C) → Prop} {w : ι → Option C},
      PuncturedColourings.valid rows good w → ∀ (p : ι), PuncturedColourings.valid rows good (PuncturedColourings.erase p w) := by
  sorry

theorem PuncturedColourings.moveAllowsEveryDeletion :
    ∀ {ι : Type u_1} {C : Type u_2} [inst : DecidableEq ι]
      [inst_1 : DecidableEq C] {rows : Set (Fin 4 → ι)} {good : (Fin 4 → C) → Prop} {k : ℕ} {u w : ι → Option C},
      PuncturedColourings.move rows good k u w →
        (∀ (i : ι), w i ≠ none) → ∀ (p : ι), PuncturedColourings.move rows good k u (PuncturedColourings.erase p w) := by
  sorry

theorem PuncturedColourings.omittedDeletionObstructs :
    ∀ {ι : Type u_1} {C : Type u_2} [inst : DecidableEq ι]
      [inst_1 : DecidableEq C] {rows : Set (Fin 4 → ι)} {good : (Fin 4 → C) → Prop} {k : ℕ} {states : Set (ι → Option C)},
      (∀ u ∈ states, ∀ (v : ι → Option C), (∃ i, v i = none) → PuncturedColourings.move rows good k u v → v ∈ states) →
        ∀ {u w : ι → Option C},
          u ∈ states →
            (∀ (i : ι), w i ≠ none) →
              ∀ {p : ι}, PuncturedColourings.erase p w ∉ states → ¬PuncturedColourings.move rows good k u w := by
  sorry

theorem PuncturedColourings.witnessHoles :
    ∀ (s : Fin 22) (i : Fin 78),
      PuncturedColourings.atPos ↑s ↑i = 7 ↔ ↑i = PuncturedColourings.holeList[↑s]?.getD 78 := by
  sorry

theorem PuncturedColourings.puncturedProgressions :
    ∀ (s : Fin 22) (a : Fin 78) (d : Fin 26),
      0 < ↑d →
        ↑a + 3 * ↑d < 78 →
          have u := PuncturedColourings.atPos ↑s ↑a;
          have v := PuncturedColourings.atPos (↑s) (↑a + ↑d);
          have w := PuncturedColourings.atPos (↑s) (↑a + 2 * ↑d);
          have z := PuncturedColourings.atPos (↑s) (↑a + 3 * ↑d);
          u = 7 ∨ v = 7 ∨ w = 7 ∨ z = 7 ∨ PuncturedColourings.equalPairs u v w z ≤ 1 := by
  sorry

theorem PuncturedColourings.restoreOne :
    ∀ {ι : Type u_1} {C : Type u_2} [inst : DecidableEq ι] [inst_1 : DecidableEq C]
      (p : ι) (w : ι → C),
      PuncturedColourings.follows {w p} (PuncturedColourings.erase p (PuncturedColourings.total w))
        (PuncturedColourings.total w) := by
  sorry

theorem PuncturedColourings.punctureCanRestore :
    ∀ {ι : Type u_1} {C : Type u_2} [inst : DecidableEq ι]
      [inst_1 : DecidableEq C] {rows : Set (Fin 4 → ι)} {good : (Fin 4 → C) → Prop} {k : ℕ},
      1 ≤ k →
        ∀ (p : ι) (w : ι → C),
          PuncturedColourings.valid rows good (PuncturedColourings.total w) →
            PuncturedColourings.move rows good k (PuncturedColourings.erase p (PuncturedColourings.total w))
              (PuncturedColourings.total w) := by
  sorry

theorem PuncturedColourings.maximalClassSupport :
    ∀ (s : Fin 22) (i : Fin 78),
      PuncturedColourings.fullColour ↑s ↑i = 0 ↔ PuncturedColourings.inClass ↑s ↑i := by
  sorry

theorem PuncturedColourings.seventeenPerClass :
    ∀ (s : Fin 22), {i | PuncturedColourings.fullColour ↑s ↑i = 0}.card = 17 := by
  sorry

theorem PuncturedColourings.maximalProgressions :
    ∀ (s : Fin 22) (a : Fin 78) (d : Fin 26),
      0 < ↑d →
        ↑a + 3 * ↑d < 78 →
          PuncturedColourings.equalPairs (PuncturedColourings.fullColour ↑s ↑a)
              (PuncturedColourings.fullColour (↑s) (↑a + ↑d)) (PuncturedColourings.fullColour (↑s) (↑a + 2 * ↑d))
              (PuncturedColourings.fullColour (↑s) (↑a + 3 * ↑d)) ≤
            1 := by
  sorry

theorem PuncturedColourings.pairClassCounts :
    {i | PuncturedColourings.pairShade ↑i = 0}.card = 17 ∧
      {i | PuncturedColourings.pairShade ↑i = 1}.card = 14 := by
  sorry

theorem PuncturedColourings.pairProgressions :
    ∀ (a : Fin 78) (d : Fin 26),
      0 < ↑d →
        ↑a + 3 * ↑d < 78 →
          PuncturedColourings.equalPairs (PuncturedColourings.pairShade ↑a) (PuncturedColourings.pairShade (↑a + ↑d))
              (PuncturedColourings.pairShade (↑a + 2 * ↑d)) (PuncturedColourings.pairShade (↑a + 3 * ↑d)) ≤
            1 := by
  sorry

end