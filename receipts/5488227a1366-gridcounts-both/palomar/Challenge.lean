module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5488227a1366; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Grid.alpha
--   Grid.schroederNumber
--   Grid.Large
--   Grid.Counts
--   Grid.Wins
--   Grid.Cells
--   Grid.Sub
--   Grid.Arena
--   Grid.Plays
--   Grid.Spans
--   Grid.Optimal
--   Grid.board
--   Grid.Run
--   Grid.frame
--   Grid.Gen
--   Grid.Dir
--   Grid.Piece
--   Grid.aNum
--   Grid.Plot
--   Grid.Reach
--   Grid.Dots
--   Grid.Near
--   Grid.Boot
--   Grid.Small

theorem Grid.both :
    ∀ (k : Nat),
      k ≥ 1 →
        Grid.alpha 2 (2 * k + 1) = (k + 1) * (3 * k + 2) * 2 ^ (k - 1) ∧
          Grid.alpha (2 * k + 1) (2 * k + 1) = Grid.schroederNumber k := by
  sorry

theorem Grid.conjecture2 :
    ∀ (k : Nat), k ≥ 1 → Grid.alpha 2 (2 * k + 1) = (k + 1) * (3 * k + 2) * 2 ^ (k - 1) := by
  sorry

theorem Grid.conjecture3_eq :
    ∀ (k : Nat), Grid.alpha (2 * k + 1) (2 * k + 1) = Grid.schroederNumber k := by
  sorry

theorem Grid.conjecture3 :
    Grid.Large fun k => Grid.alpha (2 * k + 1) (2 * k + 1) := by
  sorry

theorem Grid.schroeder_spec :
    Grid.Large Grid.schroederNumber := by
  sorry

theorem Grid.enumerates :
    ∀ (h w : Nat), Grid.Counts (Grid.Wins h w) (Grid.alpha h w) := by
  sorry

theorem Grid.plays_iff :
    ∀ {h w : Nat} {S : Grid.Cells},
      Grid.Sub S (Grid.Arena h w) → (Grid.Plays (Grid.Arena h w) S (Grid.Arena h w) ↔ Grid.Spans S (Grid.Arena h w)) := by
  sorry

theorem Grid.wins_iff :
    ∀ (h w : Nat) (S : Grid.Cells), Grid.Wins h w S ↔ Grid.Optimal (Grid.Arena h w) S := by
  sorry

theorem Grid.strip_exact :
    ∀ (k : Nat),
      k ≥ 1 → Grid.Counts (Grid.Optimal (Grid.board (2 * k) 1)) ((k + 1) * (3 * k + 2) * 2 ^ (k - 1)) := by
  sorry

theorem Grid.run_optimal :
    ∀ (k : Nat) (S : Grid.Cells),
      Grid.Optimal (Grid.board (2 * k) 1) S ↔ Grid.Run true (2 * k) 0 0 (k + 1) S ∨ Grid.Run true (2 * k) 0 1 (k + 1) S := by
  sorry

theorem Grid.five :
    ∀ {w : Bool} {m x r n a b c e f : Nat},
      r ≤ 1 →
        Grid.Counts (Grid.Run false m x 1 n) a →
          Grid.Counts (Grid.Run w m (x + 1) r n) b →
            Grid.Counts (Grid.Run false m (x + 1) (1 - r) n) c →
              Grid.Counts (Grid.Run w m (x + 2) 0 n) e →
                Grid.Counts (Grid.Run w m (x + 2) 1 n) f →
                  Grid.Counts (Grid.Run w m x r (n + 1)) ((if r = 0 then a else 0) + (b + c) + (e + f)) := by
  sorry

theorem Grid.optimal_iff_gen :
    ∀ (k : Nat) (S : Grid.Cells), Grid.Optimal (Grid.frame k).mem S ↔ Grid.Gen 0 0 k S := by
  sorry

theorem Grid.first_cut :
    ∀ {d : Bool} {x y n : Nat} {S : Grid.Cells},
      Grid.Dir d x y n S → ∃ a b, n = a + b + 1 ∧ Grid.Piece d x y a b S := by
  sorry

theorem Grid.unique_cut :
    ∀ {d : Bool} {x y a b c e : Nat} {S : Grid.Cells},
      Grid.Piece d x y a b S → Grid.Piece d x y c e S → a = c := by
  sorry

theorem Grid.square_exact :
    Grid.Large Grid.aNum ∧
      ∀ (k : Nat), Grid.Counts (Grid.Optimal (Grid.board (2 * k) (2 * k))) (Grid.aNum k) := by
  sorry

theorem Grid.reconstruction :
    ∀ (k : Nat) (π : Nat → Nat),
      Grid.Plot k π →
        ∀ (x y : Nat),
          Grid.Reach (Grid.Dots k π) x y ↔
            ∀ (i j : Nat), Grid.Near x (2 * i) → Grid.Near y (2 * j) → Grid.Boot (Grid.Small k π) i j := by
  sorry

end