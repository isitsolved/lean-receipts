module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 08c0e4c018be; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Shift.check
--   Shift.slot
--   Shift.total
--   Shift.dot
--   SphereCount.Raw
--   Sphere3.Triple
--   Reduction.counts
--   Reduction.disc
--   Reduction.roots13

theorem Shift.signs :
    ∀ (a b c d e f : Fin 4),
      Shift.check (Shift.slot 1 a) (Shift.slot 2 b) (Shift.slot 4 c) (Shift.slot 1 d) (Shift.slot 2 e) (Shift.slot 4 f) =
        true := by
  sorry

theorem Shift.divisible :
    ∀ (a b c d e f : Fin 4) (m : Nat),
      Shift.total (Shift.slot 1 a) (Shift.slot 2 b) (Shift.slot 4 c) (Shift.slot 1 d) (Shift.slot 2 e) (Shift.slot 4 f)
              true %
            7 =
          m % 7 →
        Shift.total (Shift.slot 1 a) (Shift.slot 2 b) (Shift.slot 4 c) (Shift.slot 1 d) (Shift.slot 2 e) (Shift.slot 4 f)
                false %
              7 =
            m % 7 →
          Shift.dot (Shift.slot 1 a) (Shift.slot 2 b) (Shift.slot 4 c) (Shift.slot 1 d) (Shift.slot 2 e) (Shift.slot 4 f) %
                7 =
              0 →
            Shift.dot (Shift.slot 4 f) (Shift.slot 2 e) (Shift.slot 1 d) (Shift.slot 4 c) (Shift.slot 2 b)
                    (Shift.slot 1 a) %
                  7 =
                0 →
              7 ∣ m := by
  sorry

theorem SphereCount.signature :
    ∀ (a b c d : Nat),
      1 ≤ a →
        a ≤ 6 →
          d % 2 = 1 →
            (b > 0 → d % 3 = 0) →
              (c > 0 → d % 9 = 0) →
                6 ≤ a * d →
                  189 < 108 * a + 84 * b + 112 * c → d * (108 * a + 84 * b + 112 * c - 189) ≤ 459 → SphereCount.Raw a b c d := by
  sorry

theorem Sphere3.obstruction :
    ∀ {K : Type} [inst : Lean.Grind.Field K] [Lean.Grind.IsCharP K 2] (p : Fin 6 → K) (r : K),
      Sphere3.Triple (p 0) (p 1) (p 2) r →
        (∀ (i : Fin 6), ∃ j k s, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Sphere3.Triple (p i) (p j) (p k) s) →
          (∃ i j, p i ≠ p j) →
            ((p 4 - r) * (p 5 - r) + (p 3 - r) * (p 5 - r) - (p 3 - r) * (p 4 - r)) ^ 2 =
                4 * (p 3 - r) * (p 4 - r) * (p 5 - r) ^ 2 →
              False := by
  sorry

theorem Reduction.distribution :
    Reduction.counts 15 38 27 = [6, 9, 3, 5, 5, 3, 9] ∧
      Reduction.counts 38 15 22 = [6, 6, 3, 8, 8, 3, 6] := by
  sorry

theorem Reduction.squareTests :
    ∀ (s : Bool) (h : Fin 3),
      ↑h ≠ 0 →
        ∃ i, (Reduction.disc s Reduction.roots13[↑i]! * Reduction.disc s Reduction.roots13[(↑i + ↑h) % 3]!) ^ 6 % 13 = 12 := by
  sorry

theorem Shift.twoCurves :
    ∀ (g : Nat),
      2 * g = 2 + 504 * 3 / 14 → ∀ (top : Nat), 2 * top = 2 + 504 * 51 / 14 → 7 * g + 7 * g + (7 - 1) * (7 - 1) < top := by
  sorry

end