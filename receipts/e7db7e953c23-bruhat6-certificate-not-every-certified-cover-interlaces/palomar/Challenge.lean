module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt e7db7e953c23; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Bruhat6.ReducedSix
--   Bruhat6.exchange
--   Bruhat6.permutation
--   Bruhat6.checks
--   Bruhat6.Interlaces56
--   Bruhat6.rowAt

theorem Bruhat6.not_every_certified_cover_interlaces :
    ¬∀ (u v p q : List ℕ),
        Bruhat6.ReducedSix u →
          Bruhat6.ReducedSix v →
            (∃ i j, Bruhat6.exchange (Bruhat6.permutation u) ↑i ↑j = Bruhat6.permutation v) →
              v.length = u.length + 1 →
                Bruhat6.checks u p = true →
                  Bruhat6.checks v q = true →
                    p.length = 6 → q.length = 7 → Bruhat6.Interlaces56 (Bruhat6.rowAt p) (Bruhat6.rowAt q) := by
  sorry

end