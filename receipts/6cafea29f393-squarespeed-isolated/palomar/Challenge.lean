module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 6cafea29f393; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Wave.Cells
--   Wave.Ready
--   Wave.Sub
--   Wave.Cap
--   Wave.Front
--   Wave.Shape
--   Wave.Exact
--   Wave.Shape.board
--   Wave.Shape.fastList
--   Wave.Shape.Matches
--   Wave.Shape.slowList
--   Wave.Attain
--   Wave.sums
--   Wave.total
--   Wave.gap
--   Wave.Box
--   Wave.Row
--   Wave.flipY
--   Wave.union

theorem Wave.isolated :
    ∀ {P Q : Wave.Cells} {a b : Int} {t : Nat},
      Wave.Ready a b Q t →
        Wave.Sub P (Wave.Cap a b Q) → ∀ (s : Nat), s ≤ t → Wave.Sub (Wave.run P s) (Wave.Cap a b (Wave.run Q s)) := by
  sorry

theorem Wave.barrier :
    ∀ {P : Wave.Cells} {t : Nat} {m : Int},
      Wave.Sub (Wave.run P t) (Wave.Front m 0) → ∀ (u : Nat), Wave.Sub (Wave.run P (t + u)) (Wave.Front m u) := by
  sorry

theorem Wave.Shape.parallel :
    ∀ (direct : Bool) (a b : Wave.Shape) (l : Int),
      Wave.Exact l ((a.node b).hi l) (Wave.Shape.board direct a b l) (a.node b).wait := by
  sorry

theorem Wave.Shape.extremes :
    ∀ (direct : Bool) (a b : Wave.Shape) (l : Int) (k t : Nat),
      (a.node b).size = k + 1 →
        Wave.Exact l ((a.node b).hi l) (Wave.Shape.board direct a b l) t →
          2 * k + 1 ≤ t ∧ t ≤ k * (k + 2) ∧ (t = 2 * k + 1 ↔ a.flat ∧ b.flat) ∧ (t = k * (k + 2) ↔ (a.node b).spine) := by
  sorry

theorem Wave.Shape.fast_count :
    ∀ (m : Nat),
      (Wave.Shape.fastList m).Nodup ∧
        (Wave.Shape.fastList m).length = 2 ∧
          ∀ (P : Wave.Cells), P ∈ Wave.Shape.fastList m ↔ Wave.Shape.Matches m (2 * (m + 1) + 1) P := by
  sorry

theorem Wave.Shape.slow_count :
    ∀ (m : Nat),
      (Wave.Shape.slowList m).Nodup ∧
        (Wave.Shape.slowList m).length = 2 ^ (m + 1) ∧
          ∀ (P : Wave.Cells), P ∈ Wave.Shape.slowList m ↔ Wave.Shape.Matches m ((m + 1) * (m + 1 + 2)) P := by
  sorry

theorem Wave.spectrum :
    ∀ (m t : Nat), Wave.Attain (m + 2) t ↔ 2 * m + 3 ≤ t ∧ Wave.sums m (t - (2 * m + 3)) := by
  sorry

theorem Wave.eightHoles :
    ∀ (m t : Nat),
      6 ≤ m →
        (Wave.Attain (m + 2) t ↔
          2 * m + 3 ≤ t ∧ t ≤ Wave.total (m + 1) ∧ ¬Wave.gap (t - (2 * m + 3)) ∧ ¬Wave.gap (Wave.total (m + 1) - t)) := by
  sorry

theorem Wave.run :
    Wave.Cells → Nat → Wave.Cells := by
  sorry

theorem Wave.bounded :
    ∀ {P : Wave.Cells} {a b : Int},
      Wave.Sub P (Wave.Box a b) → ∀ (t : Nat), Wave.Sub (Wave.run P t) (Wave.Box a b) := by
  sorry

theorem Wave.clock :
    ∀ {P Q : Wave.Cells} {l r a b : Int} {t u : Nat},
      Wave.Row l a P t →
        Wave.Row b r Q u →
          b = a + 2 →
            ∀ (n : Nat),
              r - l + 1 = ↑n →
                Wave.Ready l r (Wave.flipY (l + r) (Wave.union P Q)) (max t u + n) ∧
                  Wave.Exact l r (Wave.union P Q) (max t u + n) := by
  sorry

end