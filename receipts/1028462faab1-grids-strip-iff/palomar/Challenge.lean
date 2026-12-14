module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 1028462faab1; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Grid.Cells
--   Grid.Sub
--   Grid.Strip
--   Grid.Spans
--   Grid.Support
--   Grid.Spark
--   Grid.Points
--   Grid.cells
--   Grid.marks
--   Grid.singleCount
--   Grid.doubleCount
--   Grid.frame
--   Grid.Plot
--   Grid.Dots
--   Grid.Tree
--   Grid.Box
--   Grid.Terminal
--   Grid.Reach
--   Grid.Cover
--   Grid.Boot
--   Grid.Small
--   Grid.Near
--   Grid.Canonical
--   Grid.Large

theorem Grid.strip_iff :
    ∀ {m : Nat} {S : Grid.Cells},
      Grid.Sub S (Grid.Strip m) → (Grid.Spans S (Grid.Strip m) ↔ Grid.Support m S ∧ Grid.Spark S) := by
  sorry

theorem Grid.strip_min :
    ∀ {k : Nat} {L : Grid.Points},
      Grid.Sub (Grid.cells L) (Grid.Strip (2 * k)) → Grid.Spans (Grid.cells L) (Grid.Strip (2 * k)) → k + 2 ≤ List.length L := by
  sorry

theorem Grid.strip_attain :
    ∀ (k : Nat),
      ∃ L,
        List.length L = k + 2 ∧
          Grid.Sub (Grid.cells L) (Grid.Strip (2 * k)) ∧ Grid.Spans (Grid.cells L) (Grid.Strip (2 * k)) := by
  sorry

theorem Grid.marks_spec :
    ∀ (n r : Nat) (w : List Bool), w ∈ Grid.marks n r ↔ w.length = n ∧ List.count true w = r := by
  sorry

theorem Grid.marks_nd :
    ∀ (n r : Nat), (Grid.marks n r).Nodup := by
  sorry

theorem Grid.beta :
    ∀ (k : Nat), k ≥ 1 → Grid.singleCount k = 3 * k * (k + 1) * 2 ^ (k - 1) := by
  sorry

theorem Grid.strip_count :
    ∀ (k : Nat), k ≥ 1 → Grid.doubleCount k + Grid.singleCount k = (k + 1) * (3 * k + 2) * 2 ^ (k - 1) := by
  sorry

theorem Grid.square_min :
    ∀ {k : Nat} {L : Grid.Points},
      Grid.Sub (Grid.cells L) (Grid.frame k).mem → Grid.Spans (Grid.cells L) (Grid.frame k).mem → k + 1 ≤ List.length L := by
  sorry

theorem Grid.square_attain :
    ∀ (k : Nat),
      ∃ L, List.length L = k + 1 ∧ Grid.Sub (Grid.cells L) (Grid.frame k).mem ∧ Grid.Spans (Grid.cells L) (Grid.frame k).mem := by
  sorry

theorem Grid.optimal_square :
    ∀ {k : Nat} {L : Grid.Points},
      Grid.Sub (Grid.cells L) (Grid.frame k).mem →
        List.length L ≤ k + 1 →
          (Grid.Spans (Grid.cells L) (Grid.frame k).mem ↔
            ∃ π, Grid.Plot k π ∧ Grid.cells L = Grid.Dots k π ∧ Grid.Tree (Grid.Dots k π) (Grid.frame k)) := by
  sorry

theorem Grid.square_iff :
    ∀ (k : Nat) (π : Nat → Nat),
      Grid.Plot k π → (Grid.Spans (Grid.Dots k π) (Grid.frame k).mem ↔ Grid.Tree (Grid.Dots k π) (Grid.frame k)) := by
  sorry

theorem Grid.reach_boxes :
    ∀ {S : Grid.Cells} {m : Nat} {T : List Grid.Box}, Grid.Terminal S m T → Grid.Reach S = Grid.Cover T := by
  sorry

theorem Grid.dilation :
    ∀ (k : Nat) (π : Nat → Nat),
      Grid.Plot k π → ∀ (i j : Nat), Grid.Reach (Grid.Dots k π) (2 * i) (2 * j) ↔ Grid.Boot (Grid.Small k π) i j := by
  sorry

theorem Grid.reconstruction :
    ∀ (k : Nat) (π : Nat → Nat),
      Grid.Plot k π →
        ∀ (x y : Nat),
          Grid.Reach (Grid.Dots k π) x y ↔
            ∀ (i j : Nat), Grid.Near x (2 * i) → Grid.Near y (2 * j) → Grid.Boot (Grid.Small k π) i j := by
  sorry

theorem Grid.percolation_iff :
    ∀ (k : Nat) (π : Nat → Nat),
      Grid.Plot k π →
        (Grid.Spans (Grid.Dots k π) (Grid.frame k).mem ↔ ∀ (i j : Nat), i ≤ k → j ≤ k → Grid.Boot (Grid.Small k π) i j) := by
  sorry

theorem Grid.schroeder :
    ∀ {a d : Nat → Nat}, Grid.Canonical a d → Grid.Large a := by
  sorry

end