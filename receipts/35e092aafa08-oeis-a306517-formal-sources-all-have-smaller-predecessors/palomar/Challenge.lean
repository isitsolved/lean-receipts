module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 35e092aafa08; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   A306517.value
--   A306517.spaced
--   A306517.prior
--   A306517.candidate
--   A306517.Step
--   A306517.Orbit.a
--   A306517.Orbit.b
--   A306517.Orbit.c
--   A306517.Orbit.d
--   A306517.Word
--   A306517.Orbit.InOrbit

theorem A306517.all_have_smaller_predecessors :
    ∀ (k : Nat),
      A306517.value (A306517.spaced A306517.prior 1 k) < A306517.value (A306517.candidate k) ∧
        A306517.Step (A306517.spaced A306517.prior 1 k) (A306517.candidate k) := by
  sorry

theorem A306517.Orbit.four_phases :
    ∀ (m j : Nat),
      A306517.Step (A306517.Orbit.a m j) (A306517.Orbit.b m j) ∧
        A306517.Step (A306517.Orbit.b m j) (A306517.Orbit.c m j) ∧
          A306517.Step (A306517.Orbit.c m j) (A306517.Orbit.d m j) ∧
            A306517.Step (A306517.Orbit.d m j) (A306517.Orbit.a m (j + 1)) := by
  sorry

theorem A306517.Orbit.disjoint_orbits :
    ∀ {m n : Nat} {w : A306517.Word},
      m ≠ n → A306517.Orbit.InOrbit m w → A306517.Orbit.InOrbit n w → False := by
  sorry

theorem A306517.Orbit.no_orbit_word_palindromic :
    ∀ {m : Nat} {w : A306517.Word},
      A306517.Orbit.InOrbit m w → List.reverse w ≠ w := by
  sorry

end