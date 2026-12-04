module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 8625b08af2d4; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   FiveColumnBoards.positiveOf
--   FiveColumnBoards.shiftedOf
--   FiveColumnBoards.numerator
--   SixColumnBoards.positiveOf
--   SixColumnBoards.shiftedOf
--   SixColumnBoards.numerator
--   Strip.Wheels.allWindows

theorem FiveColumnBoards.recurrence :
    ∀ (n : Nat),
      Strip.count 5 (n + 10) =
        Strip.count 5 (n + 9) + 3 * Strip.count 5 (n + 6) + Strip.count 5 (n + 4) + 3 * Strip.count 5 (n + 3) +
          Strip.count 5 n := by
  sorry

theorem FiveColumnBoards.initial :
    List.map (Strip.count 5) (List.range 10) = [1, 1, 1, 4, 7, 11, 18, 34, 59, 100] := by
  sorry

theorem FiveColumnBoards.generating_function_coefficients :
    ∀ (n : Nat),
      FiveColumnBoards.positiveOf (Strip.count 5) n =
        FiveColumnBoards.shiftedOf (Strip.count 5) 1 n + 3 * FiveColumnBoards.shiftedOf (Strip.count 5) 4 n +
                FiveColumnBoards.shiftedOf (Strip.count 5) 6 n +
              3 * FiveColumnBoards.shiftedOf (Strip.count 5) 7 n +
            FiveColumnBoards.shiftedOf (Strip.count 5) 10 n +
          FiveColumnBoards.numerator n := by
  sorry

theorem FiveColumnBoards.eventual_shift_independence :
    ∀ (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Rat) (N : Nat),
      (∀ (n : Nat),
          N ≤ n →
            p0 * ↑(Strip.count 5 n) + p1 * ↑(Strip.count 5 (n + 1)) + p2 * ↑(Strip.count 5 (n + 2)) +
                            p3 * ↑(Strip.count 5 (n + 3)) +
                          p4 * ↑(Strip.count 5 (n + 4)) +
                        p5 * ↑(Strip.count 5 (n + 5)) +
                      p6 * ↑(Strip.count 5 (n + 6)) +
                    p7 * ↑(Strip.count 5 (n + 7)) +
                  p8 * ↑(Strip.count 5 (n + 8)) +
                p9 * ↑(Strip.count 5 (n + 9)) =
              0) →
        p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧ p3 = 0 ∧ p4 = 0 ∧ p5 = 0 ∧ p6 = 0 ∧ p7 = 0 ∧ p8 = 0 ∧ p9 = 0 := by
  sorry

theorem SixColumnBoards.recurrence :
    ∀ (n : Nat),
      Strip.count 6 (n + 13) =
        Strip.count 6 (n + 12) + 4 * Strip.count 6 (n + 9) + Strip.count 6 (n + 8) + 3 * Strip.count 6 (n + 7) +
                6 * Strip.count 6 (n + 6) +
              2 * Strip.count 6 (n + 4) +
            4 * Strip.count 6 (n + 3) +
          Strip.count 6 n := by
  sorry

theorem SixColumnBoards.initial :
    List.map (Strip.count 6) (List.range 13) =
      [1, 1, 1, 5, 10, 18, 32, 62, 118, 227, 439, 839, 1592] := by
  sorry

theorem SixColumnBoards.generating_function_coefficients :
    ∀ (n : Nat),
      SixColumnBoards.positiveOf (Strip.count 6) n =
        SixColumnBoards.shiftedOf (Strip.count 6) 1 n + 4 * SixColumnBoards.shiftedOf (Strip.count 6) 4 n +
                      SixColumnBoards.shiftedOf (Strip.count 6) 5 n +
                    3 * SixColumnBoards.shiftedOf (Strip.count 6) 6 n +
                  6 * SixColumnBoards.shiftedOf (Strip.count 6) 7 n +
                2 * SixColumnBoards.shiftedOf (Strip.count 6) 9 n +
              4 * SixColumnBoards.shiftedOf (Strip.count 6) 10 n +
            SixColumnBoards.shiftedOf (Strip.count 6) 13 n +
          SixColumnBoards.numerator n := by
  sorry

theorem SixColumnBoards.eventual_shift_independence :
    ∀ (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Rat) (N : Nat),
      (∀ (n : Nat),
          N ≤ n →
            p0 * ↑(Strip.count 6 n) + p1 * ↑(Strip.count 6 (n + 1)) + p2 * ↑(Strip.count 6 (n + 2)) +
                                  p3 * ↑(Strip.count 6 (n + 3)) +
                                p4 * ↑(Strip.count 6 (n + 4)) +
                              p5 * ↑(Strip.count 6 (n + 5)) +
                            p6 * ↑(Strip.count 6 (n + 6)) +
                          p7 * ↑(Strip.count 6 (n + 7)) +
                        p8 * ↑(Strip.count 6 (n + 8)) +
                      p9 * ↑(Strip.count 6 (n + 9)) +
                    p10 * ↑(Strip.count 6 (n + 10)) +
                  p11 * ↑(Strip.count 6 (n + 11)) +
                p12 * ↑(Strip.count 6 (n + 12)) =
              0) →
        p0 = 0 ∧
          p1 = 0 ∧ p2 = 0 ∧ p3 = 0 ∧ p4 = 0 ∧ p5 = 0 ∧ p6 = 0 ∧ p7 = 0 ∧ p8 = 0 ∧ p9 = 0 ∧ p10 = 0 ∧ p11 = 0 ∧ p12 = 0 := by
  sorry

theorem Strip.Wheels.wheels_up_to_six :
    ∀ (w : Nat),
      1 ≤ w →
        w ≤ 6 →
          ∀ (xs : List (Strip.Row w)),
            Strip.legalFrom (Strip.blank w) (Strip.blank w) xs = true →
              Strip.Wheels.allWindows (Strip.blank w :: Strip.blank w :: (xs ++ [Strip.blank w, Strip.blank w])) := by
  sorry

theorem Strip.Wheels.width_seven_failure :
    ∃ xs,
      xs.length = 7 ∧
        Strip.legalFrom (Strip.blank 7) (Strip.blank 7) xs = true ∧
          ¬Strip.Wheels.allWindows (Strip.blank 7 :: Strip.blank 7 :: (xs ++ [Strip.blank 7, Strip.blank 7])) := by
  sorry

end