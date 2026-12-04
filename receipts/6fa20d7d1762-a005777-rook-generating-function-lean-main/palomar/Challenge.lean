module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 6fa20d7d1762; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OMA.S_oeis_a005777.a

theorem OMA.S_oeis_a005777.main :
    ((PowerSeries.mk fun n => ↑(OMA.S_oeis_a005777.a n)) -
          (PowerSeries.X + 4 * PowerSeries.X ^ 2 - 15 * PowerSeries.X ^ 3)) *
        ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3) ^ 3) =
      PowerSeries.X ^ 3 *
        (33 - 69 * PowerSeries.X + 16 * PowerSeries.X ^ 2 - 14 * PowerSeries.X ^ 3 + 82 * PowerSeries.X ^ 4 -
                    8 * PowerSeries.X ^ 5 -
                  20 * PowerSeries.X ^ 6 -
                38 * PowerSeries.X ^ 7 +
              9 * PowerSeries.X ^ 8 +
            9 * PowerSeries.X ^ 9 +
          8 * PowerSeries.X ^ 10) := by
  sorry

end