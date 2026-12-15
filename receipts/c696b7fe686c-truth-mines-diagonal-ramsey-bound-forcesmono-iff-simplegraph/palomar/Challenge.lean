module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt c696b7fe686c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   DiagonalRamsey.ForcesMono
--   DiagonalRamsey.diagonalRamseyNumber
--   DiagonalRamsey.EventualUpper

theorem DiagonalRamsey.forcesMono_iff_simpleGraph :
    ∀ (k n : ℕ),
      DiagonalRamsey.ForcesMono k n ↔ ∀ (G : SimpleGraph (Fin n)), ∃ S, G.IsNClique k S ∨ Gᶜ.IsNClique k S := by
  sorry

theorem DiagonalRamsey.diagonalRamseyNumber_isLeast :
    ∀ (k : ℕ),
      IsLeast {n | DiagonalRamsey.ForcesMono k n} (DiagonalRamsey.diagonalRamseyNumber k) := by
  sorry

theorem DiagonalRamsey.diagonalRamseyNumber_one :
    DiagonalRamsey.diagonalRamseyNumber 1 = 1 := by
  sorry

theorem DiagonalRamsey.diagonalRamseyNumber_two :
    DiagonalRamsey.diagonalRamseyNumber 2 = 2 := by
  sorry

theorem DiagonalRamsey.diagonalRamseyNumber_three :
    DiagonalRamsey.diagonalRamseyNumber 3 = 6 := by
  sorry

theorem DiagonalRamsey.diagonal_ramsey :
    DiagonalRamsey.EventualUpper (623 / 200) := by
  sorry

theorem DiagonalRamsey.ramsey_two_edge_colours :
    ∃ K, ∀ (k : ℕ), K ≤ k → DiagonalRamsey.ForcesMono k ⌊(623 / 200) ^ k⌋₊ := by
  sorry

theorem DiagonalRamsey.diagonalRamseyNumber_le_floor :
    ∃ K,
      ∀ (k : ℕ), K ≤ k → DiagonalRamsey.diagonalRamseyNumber k ≤ ⌊(623 / 200) ^ k⌋₊ := by
  sorry

theorem DiagonalRamsey.diagonalRamseyNumber_growth_rate :
    Filter.limsup
        (fun k => ↑(DiagonalRamsey.diagonalRamseyNumber k) ^ (↑k)⁻¹) Filter.atTop ≤
      623 / 200 := by
  sorry

end