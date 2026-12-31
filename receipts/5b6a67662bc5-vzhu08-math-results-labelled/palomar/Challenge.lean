module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5b6a67662bc5; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Colour.rate
--   Colour.degree
--   Colour.excess
--   Colour.event
--   Colour.hits
--   Colour.poisson

theorem Colour.labelled :
    ∀ {V I : Type} [inst : Fintype V] [inst_1 : DecidableEq V] [inst_2 : Fintype I]
      [inst_3 : DecidableEq I] (E : I → Finset V) (c R : ℕ),
      2 ≤ c →
        (∀ (i : I), 2 ≤ (E i).card ∧ (E i).card ≤ R) →
          have q := Colour.rate c E;
          have W := ∑ i, q i ^ 2;
          have D := ∑ v, Colour.degree E q v;
          have V₂ := ∑ i, ∑ j, Colour.excess c E q i j;
          ∀ (A : Set (I → ℕ)),
            |Colour.event (Colour.hits E) A - Colour.poisson q A| ≤
              W + 3 * V₂ + √2 * D * √(↑(R.choose 2) * (W + V₂ / (↑c - 1))) := by
  sorry

end