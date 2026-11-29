module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt b625da274607; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Equalizing.Shortest
--   Equalizing.start
--   Equalizing.scale
--   Equalizing.run
--   Equalizing.longWord
--   Equalizing.TableEntry

theorem Equalizing.family :
    ∀ (t : ℕ),
      (∃ w m, Equalizing.Shortest (Equalizing.start t, 0) w m) ∧
        (∀ (w : List Bool) (m : ℕ),
            Equalizing.Shortest (Equalizing.start t, 0) w m → 16 * Equalizing.scale t + 12 * t + 8 ≤ m) ∧
          Equalizing.run (Equalizing.longWord t) (Equalizing.start t, 0) =
            (16 * Equalizing.scale t, 16 * Equalizing.scale t) := by
  sorry

theorem Equalizing.refutes_table_conjecture :
    ¬∀ (n k : ℕ),
        k ≤ n → ∃ m, Equalizing.TableEntry (n, k) m ∧ ∀ (v : List Bool) (z : ℕ), Equalizing.run v (n, k) = (z, z) → m ≤ z := by
  sorry

end